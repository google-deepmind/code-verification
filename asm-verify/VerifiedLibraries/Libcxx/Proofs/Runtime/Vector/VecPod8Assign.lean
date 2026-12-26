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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod8
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.VecPod8AssignWithSizeDecomp

/-!
# LLVM 22 `libc++` 8-Byte POD `std::__1::vector<T>::__assign_with_size` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod8Assign`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt` and `AbiCallOk`)
for canonical LLVM 22 `libc++` `-fno-exceptions` 8-byte trivially-copyable POD
`std::__1::vector<T>::__assign_with_size(const T* first, const T* last, difference_type n)`
(`vecPod8AssignWithSizeCanonAtom`, `324` B, `81` insns, `64`-byte stack frame, `6` `.call26`
relocations — `5` live plus `1` dead `__throw_length_error` call at `+0x140`):

1. **Empty-vector template** (`vecPod8AssignEmptyCallSpec` / `vecPod8AssignEmptySpec`,
   `libcxx_vecPod8_assign_with_size_empty_{liveVeneers_,}{fnSpecAt,abi_ok}`):
   starts from an empty 24-byte vector header (`__begin_ = __end_ = __cap_ = 0`), allocates
   `8 * n` bytes via `_Znwm`, copies `8 * n` bytes from `[first, first + 8 * n)` via `memcpy`,
   and stores `{newBuf, newBuf + 8 * n, newBuf + 8 * n}`. Requires only `_Znwm` and `memcpy`
   (no `_ZdlPvm` or `memmove`), with `stackNeed = 64 + newStack`.
2. **General template** (`vecPod8AssignWithSizeCallSpec` / `vecPod8AssignWithSizeSpec`,
   `libcxx_vecPod8_assign_with_size_{liveVeneers_,}{fnSpecAt,abi_ok}`):
   parametric in `{α : Type}`, `(elemRep, elemBytes)`, `(block, allocPre, allocMid, allocPost)`
   over `CxxVecAtPtr block 8 elemRep`, covering all control-flow paths:
   - `n > cap`: frees the old buffer via `_ZdlPvm(oldBuf, 8 * cap)` when `cap ≠ 0`, allocates
     `8 * n` bytes via `_Znwm`, copies `8 * n` bytes via `memcpy`, and updates
     `{newBuf, newBuf + 8 * n, newBuf + 8 * n}`.
   - `n ≤ len` (including `n = 0`): copies `8 * n` bytes via `memmove(bufPtr, first, 8 * n)`,
     reclaims `[bufPtr + 8 * n, bufPtr + 8 * len)` to uninitialized spare capacity, and sets
     `__end_ = bufPtr + 8 * n`.
   - `len < n ≤ cap`: overwrites the first `len` elements via `memmove(bufPtr, first, 8 * len)`,
     copies the remaining `n - len` 8-byte words via the inline loop (`0xfc..0x10c`) into spare
     capacity, and sets `__end_ = bufPtr + 8 * n`.
3. **`CxxAbiIface` specialization wrappers** over `CxxVecAtPtr` and `CxxVecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.VecPod8AssignWithSizeDecomp

/-! ## 1. Public Capacity, Element Rep, Callee Specs, & Live-Veneer Predicate -/

public section

/-- Post-assign element capacity for LLVM 22 `libc++` 8-byte POD
    `std::__1::vector<T>::__assign_with_size`: preserves `cap` when `n ≤ cap`, and deallocates
    then allocates exactly `n` elements when `cap < n`. -/
@[expose] def vecPod8AssignCap (cap n : Nat) : Nat :=
  if n ≤ cap then cap else n

/-- The `5` live `.call26` relocation offsets in `vecPod8AssignWithSizeCanonAtom`
    (`0x44` `_ZdlPvm`, `0x8c` `_Znwm`, `0xc4` `memcpy`, `0xe8` `memmove`, `0x120` `memmove`),
    omitting the dead `__throw_length_error` call at `0x140`. -/
@[expose] def vecPod8AssignLiveRelocOffsets : List Nat :=
  [0x44, 0x8c, 0xc4, 0xe8, 0x120]

/-- Persistent predicate asserting that every live `.call26` relocation in
    `vecPod8AssignWithSizeCanonAtom` (`vecPod8AssignLiveRelocOffsets`, excluding the dead throw
    site at `0x140`) has a 4-byte aligned, loaded veneer whenever `pl.veneerAt` is `some`. -/
@[expose] def VecPod8AssignLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ vecPod8AssignLiveRelocOffsets ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod8AssignLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod8AssignLiveVeneersLoaded real pl) := by
  unfold VecPod8AssignLiveVeneersLoaded
  infer_instance

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod8AssignLiveVeneersLoaded real pl`. -/
theorem vecPod8AssignLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod8AssignLiveVeneersLoaded real pl := by
  have hget := @AtomVeneersLoaded.get real pl
  unfold VecPod8AssignLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- Discharge `VecPod8AssignLiveVeneersLoaded` from `veneerAt = none` at all live offsets in
    `vecPod8AssignLiveRelocOffsets`, leaving the dead throw site at `0x140` unconstrained. -/
theorem vecPod8AssignLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off ∈ vecPod8AssignLiveRelocOffsets, pl.veneerAt real.id off = none) :
    emp ⊢ VecPod8AssignLiveVeneersLoaded real pl := by
  unfold VecPod8AssignLiveVeneersLoaded
  ipm enter
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hoff, hven⟩
  rw [hno r.offset hoff] at hven
  cases hven

/-- Minimal exact-size `operator new(size_t)` (`_Znwm`) `AbiSpec` sufficient for
    8-byte POD `std::__1::vector<T>::__assign_with_size` reallocation. -/
@[expose] def vecPod8AssignNewSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + reqBytes < 2 ^ 63⌝ ∗
    ptsToUninit rb'.x0 reqBytes ∗
    block rb'.x0 reqBytes ∗
    allocPost

/-- Minimal exact-block sized `operator delete(void*, size_t)` (`_ZdlPvm`) `AbiSpec`
    sufficient for 8-byte POD `std::__1::vector<T>::__assign_with_size` reallocation. -/
@[expose] def vecPod8AssignDeleteSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocPre
  post := fun _ _ => allocPost

/-- Allocator-parametric ProofLib V2 `CallSpec` for LLVM 22 `libc++` 8-byte POD
    `std::__1::vector<T>::__assign_with_size(vec, first, last, n)` starting from an empty vector
    (`__begin_ = __end_ = __cap_ = 0`) with a non-empty source range (`8 ≤ srcBs.length < 2 ^ 63`,
    `srcBs.length % 8 = 0`). -/
@[expose] def vecPod8AssignEmptyCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  .fn4_void (stackNeed := stackNeed)
    (pre := fun vecPtr firstPtr lastPtr nBV =>
      ⌜srcBs.length % 8 = 0 ∧ 8 ≤ srcBs.length ∧ srcBs.length < 2 ^ 63 ∧
        lastPtr = firstPtr + BitVec.ofNat 64 srcBs.length ∧
        nBV = BitVec.ofNat 64 (srcBs.length / 8) ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        firstPtr.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      ptsTo firstPtr dqSrc srcBs ∗
      allocPre)
    (post := fun vecPtr firstPtr _ _ =>
      (∃ₛ newBuf : BitVec 64,
        ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + srcBs.length < 2 ^ 63⌝ ∗
        ptsToU64 vecPtr .full newBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 srcBs.length) ∗
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 srcBs.length) ∗
        ptsTo newBuf .full srcBs ∗
        block newBuf srcBs.length) ∗
      ptsTo firstPtr dqSrc srcBs ∗
      allocPost)

/-- Allocator-parametric `AbiSpec` corresponding to `vecPod8AssignEmptyCallSpec`. -/
@[expose] def vecPod8AssignEmptySpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (stackNeed : Nat) : AbiSpec :=
  (vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs stackNeed).toAbiSpec

/-- Allocator-parametric ProofLib V2 `CallSpec` for LLVM 22 `libc++` 8-byte POD
    `std::__1::vector<T>::__assign_with_size(vec, first, last, n)` over `CxxVecAtPtr` covering
    all paths (`n > cap`, `n ≤ len` including `n = 0`, and `len < n ≤ cap`). -/
@[expose] def vecPod8AssignWithSizeCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (stackNeed : Nat) : CallSpec :=
  .fn4_void (stackNeed := stackNeed)
    (pre := fun vecPtr firstPtr lastPtr nBV =>
      ⌜lastPtr = firstPtr + BitVec.ofNat 64 (8 * srcXs.length) ∧
        nBV = BitVec.ofNat 64 srcXs.length ∧
        firstPtr.toNat + 8 * srcXs.length ≤ 2 ^ 64 ∧
        srcXs.length < 2 ^ 60⌝ ∗
      CxxVecAtPtr block 8 elemRep vecPtr cap bufPtr xs ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
      allocPre)
    (post := fun vecPtr firstPtr _ _ =>
      (∃ₛ newBuf : BitVec 64,
        CxxVecAtPtr block 8 elemRep vecPtr
          (vecPod8AssignCap cap srcXs.length) newBuf srcXs) ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
      allocPost)

/-- Allocator-parametric `AbiSpec` corresponding to `vecPod8AssignWithSizeCallSpec`. -/
@[expose] def vecPod8AssignWithSizeSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (stackNeed : Nat) : AbiSpec :=
  (vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
    bufPtr cap xs dqSrc srcXs stackNeed).toAbiSpec

end -- public section

/-! ## 2. Private Live-Veneer Transport, Bitvector Helpers, & V5 Environment -/

private theorem vecPod8Assign_liveOffset_check :
    vecPod8AssignWithSizeCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod8AssignWithSize_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then vecPod8AssignLiveRelocOffsets.contains r.offset
        else true
      else true) = true := by decide

private theorem VecPod8AssignLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset ∈ vecPod8AssignLiveRelocOffsets) (hven : pl.veneerAt real.id r.offset = some v) :
    VecPod8AssignLiveVeneersLoaded real pl ⊢
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
  unfold VecPod8AssignLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _ (pure_intro (φ := r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ vecPod8AssignLiveRelocOffsets ∧ pl.veneerAt real.id r.offset = some v)
      ⟨hmem, hkind, hoff, hven⟩)) ?_
  exact sepImp_elim Entails.rfl

private theorem liveVeneers_transport_of_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true) :
    VecPod8AssignLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod8AssignWithSizeCanonAtom vecPod8AssignWithSize_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8AssignWithSizeId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  have hMatch' := hMatch
  unfold isVecPod8AssignWithSizeAtom at hMatch'
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
  obtain ⟨⟨_, hrels⟩, _⟩ := hMatch'
  let idMap := vectorIdMap1 canonVecPod8AssignWithSizeId real.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  have hid : real.id = idMap vecPod8AssignWithSizeCanonAtom.id := by
    change real.id = vectorIdMap1 canonVecPod8AssignWithSizeId real.id canonVecPod8AssignWithSizeId
    simp [vectorIdMap1]
  have hget := @VecPod8AssignLiveVeneersLoaded.get real pl
  unfold AtomLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, hlive, hven⟩
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hkindB : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h1 | h1 <;> simp [h1]
  have hliveB : vecPod8AssignWithSize_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hbMem, hbNotDead, hlo, hhi⟩
    rw [List.any_eq_true]
    exact ⟨b, hbMem, by simp [hbNotDead, hlo, hhi]⟩
  have hoffB : vecPod8AssignLiveRelocOffsets.contains r.offset = true := by
    have hchk := List.all_eq_true.mp vecPod8Assign_liveOffset_check
    have hr := hchk r hmem
    simpa [hkindB, hliveB] using hr
  have hoff : r.offset ∈ vecPod8AssignLiveRelocOffsets := by
    simpa [List.contains_iff_mem] using hoffB
  have hoff' : (remapReloc0 idMap symMap r).offset ∈ vecPod8AssignLiveRelocOffsets := by
    simpa [remapReloc0, remapReloc0For] using hoff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have hv : pl.veneerAt (idMap vecPod8AssignWithSizeCanonAtom.id) r.offset = some v := by
      simpa [pullPlacement0] using hven
    simpa [← hid, remapReloc0, remapReloc0For] using hv
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hoff' hven')
  ipm goal exact hV

private theorem vecPod8Assign_l1_noTls : fnUsesTlsBase vecPod8AssignWithSize_l1 = false := by
  decide

private theorem vecPod8Assign_lk0 :
    vecPod8AssignWithSize_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by decide

private theorem vecPod8Assign_lk1 :
    vecPod8AssignWithSize_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem vecPod8Assign_lk2 :
    vecPod8AssignWithSize_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem vecPod8Assign_lk3 :
    vecPod8AssignWithSize_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem vecPod8Assign_aapcsPres :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ (aapcs64CallConv 4 0 0 0 false).preservedLocs :=
  fun _ hl => hl

private theorem vecPod8Assign_frame_eq :
    vecPod8AssignWithSize_hints.frameSize = 64 := by decide

private theorem vecPod8Assign_noJump26 :
    vecPod8AssignWithSizeCanonAtom.relocs.all (fun r => r.kind != .jump26) = true := by decide

private theorem vecPod8Assign_callees_ok :
    vecPod8AssignWithSize_hints.callees.all (fun d =>
      (d.sym == 0 && d.ccId == 1 && d.target == .sym "_ZdlPvm" false && d.addend == 0 &&
        d.flavor == .sysv) ||
      (d.sym == 1 && d.ccId == 2 && d.target == .sym "_Znwm" false && d.addend == 0 &&
        d.flavor == .sysv) ||
      (d.sym == 2 && d.ccId == 3 && d.target == .sym "memcpy" false && d.addend == 0 &&
        d.flavor == .sysv) ||
      (d.sym == 3 && d.ccId == 3 && d.target == .sym "memmove" false && d.addend == 0 &&
        d.flavor == .sysv)) = true := by decide

private theorem abiFlavor_beq_sysv {f : AbiFlavor} (h : (f == .sysv) = true) : f = .sysv := by
  cases f
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private theorem vecPod8ThrowLenSymMap_live_fix (throwLenSym : String) :
    vecPod8ThrowLenSymMap throwLenSym "_ZdlPvm" = "_ZdlPvm" ∧
    vecPod8ThrowLenSymMap throwLenSym "_Znwm" = "_Znwm" ∧
    vecPod8ThrowLenSymMap throwLenSym "memcpy" = "memcpy" ∧
    vecPod8ThrowLenSymMap throwLenSym "memmove" = "memmove" := by
  simp [vecPod8ThrowLenSymMap, vecPod8ThrowLengthErrorSym]

private def vecPod8AssignProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := vecPod8AssignWithSize_l2, cc := 0 }

private def vecPod8AssignSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_ZdlPvm"
  | 1 => pl.symAddr "_Znwm"
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "memmove"
  | _ => entry

private def vecPod8AssignEmptyStackOf (newStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => newStack
  | 2 => 0
  | 3 => 0
  | _ => 64 + newStack

private def vecPod8AssignStackOf (newStack deleteStack : Nat) : SymId → Nat
  | 0 => deleteStack
  | 1 => newStack
  | 2 => 0
  | 3 => 0
  | _ => 64 + Nat.max newStack deleteStack

private def v4Pod8NewSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => match xs with
      | [req] => ⌜req = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
        ptsToUninit ptr reqBytes ∗
        block ptr reqBytes ∗
        allocPost
      | _ => ⌜False⌝)

private def v4Pod8DeleteSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64) (oldBytes : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun xs => match xs with
      | [p, s] =>
        ⌜p = oldBuf ∧ s = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf oldBytes ∗
        block oldBuf oldBytes ∗
        allocPre
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def v4Pod8MemcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst srcBs.length ∗
        ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] =>
        ptsTo dst .full srcBs ∗
        ptsTo src dq srcBs ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def v4Pod8MemmoveSpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜dstBs.length = n.toNat ∧
          srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full dstBs ∗
        ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] =>
        ptsTo dst .full srcBs ∗
        ptsTo src dq srcBs ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

/-- External environment for the empty-vector template (only `_Znwm` and `memcpy`). -/
private def vecPod8AssignEmptyExt (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8)) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (vecPod8AssignSymAddr pl entry) vecPod8AssignWithSize_ccTable
  let e1 := e0.withCallFam 1 2 (fun _ : Unit => v4Pod8NewSpec allocPre allocPost block srcBs.length)
  e1.withCallFam 2 3 (fun _ : Unit => v4Pod8MemcpyUninitSpec dqSrc srcBs)

private theorem vecPod8AssignEmptyExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocPost : SepProp}
    {dqSrc : Dfrac} {srcBs : List (BitVec 8)} {newStack : Nat}
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    Arm64ExtSound onExit ctx
      (vecPod8AssignEmptyExt pl entry block allocPre allocPost dqSrc srcBs)
      (vecPod8AssignEmptyStackOf newStack) .sysv := by
  unfold vecPod8AssignEmptyExt v4Pod8NewSpec v4Pod8MemcpyUninitSpec
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun _ : Unit => memcpyUninitSpec dqSrc srcBs)
    ?_ vecPod8Assign_lk3 (fun _ => Nat.le_refl _)
    (fun _ rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hLen, hD, hS⟩ => ?_
      refine pure_sepConj_intro_left ⟨hLen, hD, hS⟩ ?_
      rw [hLen]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun _ => hmemcpy)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1)
    (abiSpec := fun _ : Unit => vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack)
    (arm64ExtSound_empty _ _ _) vecPod8Assign_lk2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun _ => hnew)

/-- External environment for the general template (`_ZdlPvm`, `_Znwm`, `memcpy`, `memmove`). -/
private def vecPod8AssignExt (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap n : Nat) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (vecPod8AssignSymAddr pl entry) vecPod8AssignWithSize_ccTable
  let e1 := e0.withCallFam 0 1 (fun _ : PLift (cap < n ∧ cap ≠ 0) =>
    v4Pod8DeleteSpec allocPre allocMid block bufPtr (8 * cap))
  let e2 := e1.withCallFam 1 2 (fun _ : PLift (cap < n) =>
    v4Pod8NewSpec allocMid allocPost block (8 * n))
  let e3 := e2.withCallFam 2 3 (fun p : Dfrac × List (BitVec 8) =>
    v4Pod8MemcpyUninitSpec p.1 p.2)
  e3.withCallFam 3 3 (fun p : Dfrac × List (BitVec 8) × List (BitVec 8) =>
    v4Pod8MemmoveSpec p.1 p.2.1 p.2.2)

private theorem vecPod8AssignExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap n newStack deleteStack : Nat}
    (hdel : cap < n → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack))
    (hnew : cap < n →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod8AssignNewSpec allocMid allocPost block (8 * n) newStack))
    (hmemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hmemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    Arm64ExtSound onExit ctx
      (vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap n)
      (vecPod8AssignStackOf newStack deleteStack) .sysv := by
  unfold vecPod8AssignExt v4Pod8DeleteSpec v4Pod8NewSpec v4Pod8MemcpyUninitSpec v4Pod8MemmoveSpec
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) × List (BitVec 8) => memmoveSpec p.1 p.2.1 p.2.2)
    ?_ vecPod8Assign_lk3 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hmemmove p.1 p.2.1 p.2.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    ?_ vecPod8Assign_lk3 (fun _ => Nat.le_refl _)
    (fun p rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hLen, hD, hS⟩ => ?_
      refine pure_sepConj_intro_left ⟨hLen, hD, hS⟩ ?_
      rw [hLen]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hmemcpy p.1 p.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1)
    (abiSpec := fun _ : PLift (cap < n) =>
      vecPod8AssignNewSpec allocMid allocPost block (8 * n) newStack)
    ?_ vecPod8Assign_lk2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨hG⟩ => hnew hG)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 0)
    (abiSpec := fun _ : PLift (cap < n ∧ cap ≠ 0) =>
      vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack)
    (arm64ExtSound_empty _ _ _) vecPod8Assign_lk1 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨⟨hG, hC⟩⟩ => hdel hG hC)

/-- Lowering soundness helper shared by both empty and general templates. -/
private theorem vecPod8Assign_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {maxCalleeStack : Nat}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hSymAddr : ext.symAddr = vecPod8AssignSymAddr pl (pl.atomAddr real.id))
    (hCcTable : ext.callConvs = vecPod8AssignWithSize_ccTable)
    (hStkLe : stackOf 0 ≤ maxCalleeStack ∧ stackOf 1 ≤ maxCalleeStack ∧
      stackOf 2 ≤ maxCalleeStack ∧ stackOf 3 ≤ maxCalleeStack)
    (hSnEq : 64 + maxCalleeStack = stackOf 4) :
    ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr →
      envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 4 0 0 0 false) (stackOf 4) .sysv vecPod8AssignWithSize_l2 := by
  intro envCtx _ _ _ hEnvCalls
  let idMap := vectorIdMap1 canonVecPod8AssignWithSizeId real.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hFix := vecPod8ThrowLenSymMap_live_fix throwLenSym
  have hCodeP : ctx ⊢ CodeAtomLoaded vecPod8AssignWithSizeCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod8AssignWithSize_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod8AssignWithSizeCanonAtom
      vecPod8AssignWithSize_hints pl' :=
    Entails.trans hVen (liveVeneers_transport_of_match hMatch)
  have hCalAll : ∀ d ∈ vecPod8AssignWithSize_hints.callees,
      (d.sym = 0 ∧ d.ccId = 1 ∧ d.target = .sym "_ZdlPvm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.ccId = 2 ∧ d.target = .sym "_Znwm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.ccId = 3 ∧ d.target = .sym "memcpy" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 3 ∧ d.ccId = 3 ∧ d.target = .sym "memmove" false ∧ d.addend = 0 ∧ d.flavor = .sysv) := by
    have hall := List.all_eq_true.mp vecPod8Assign_callees_ok
    intro d hd
    have h := hall d hd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc] at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2, h3, h4, abiFlavor_beq_sysv h5⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, abiFlavor_beq_sysv h5⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, abiFlavor_beq_sysv h5⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, abiFlavor_beq_sysv h5⟩))
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit vecPod8AssignWithSizeCanonAtom pl' ctx vecPod8AssignWithSize_ccTable
    (aapcs64CallConv 4 0 0 0 false) vecPod8AssignWithSize_hints vecPod8AssignWithSize_l1
    envCtx maxCalleeStack (fun d => stackOf d.sym)
    vecPod8Assign_lk0 vecPod8Assign_aapcsPres vecPod8Assign_l1_noTls
    hCodeP hVen' vecPod8AssignWithSize_atom_ok
    (fun d hd => by
      rcases hCalAll d hd with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [hS]; exact hStkLe.1
      · rw [hS]; exact hStkLe.2.1
      · rw [hS]; exact hStkLe.2.2.1
      · rw [hS]; exact hStkLe.2.2.2)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      rcases hCalAll desc hMem with
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩ |
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hCcTable]; exact hLk) hSig hCall
        simpa [hSymAddr, vecPod8AssignSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hCcTable]; exact hLk) hSig hCall
        simpa [hSymAddr, vecPod8AssignSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hCcTable]; exact hLk) hSig hCall
        simpa [hSymAddr, vecPod8AssignSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hCcTable]; exact hLk) hSig hCall
        simpa [hSymAddr, vecPod8AssignSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.2] using hSp)
    (hTailTop := Or.inr (Or.inl vecPod8Assign_noJump26))
  have hRef := L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod8AssignWithSize_l1 {}
    (by intro _ _ h; cases h) (L2.rawTableConsistent_empty arm64V4Arch)
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := vecPod8AssignWithSize_l2) (fnLo := vecPod8AssignWithSize_l1)
    rfl (Entails.refl ctx) hRef hLo1
  have hEntryEq : pl'.atomAddr vecPod8AssignWithSizeCanonAtom.id = ext.symAddr 4 := by
    rw [hSymAddr]
    change pl'.atomAddr canonVecPod8AssignWithSizeId = pl.atomAddr real.id
    simp [pl', pullPlacement0, idMap, vectorIdMap1]
  have hFrameEq : vecPod8AssignWithSize_hints.frameSize + maxCalleeStack = stackOf 4 := by
    rw [vecPod8Assign_frame_eq]; exact hSnEq
  rw [← hEntryEq, ← hFrameEq]
  exact hLo2.forget

/-! ## 3. Private Arithmetic, SL Helpers, & Word-Copy Loop (`B11`) -/

private theorem bv64_add_nat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_sub_add_cancel (p : BitVec 64) (a : Nat) :
    p + BitVec.ofNat 64 a - p = BitVec.ofNat 64 a := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_toNat_add_ofNat {p : BitVec 64} {k : Nat} (h : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_eq_iff {p : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hsub : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
      have := congrArg (fun x => x - p) h
      simpa [bv64_sub_add_cancel] using this
    have hnat := congrArg BitVec.toNat hsub
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hnat
  · intro h; rw [h]

private theorem sshiftRight_of_msb_false (x : BitVec 64) (k : Nat) (h : x.msb = false) :
    x.sshiftRight k = x >>> k := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
  by_cases hlt : i + k < 64
  · simp [hlt, show k + i = i + k by omega]
  · simp [show ¬(k + i < 64) by omega, h, BitVec.getLsbD_of_ge x (k + i) (by omega)]

private theorem ashr_mul8_3 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    split <;> simp <;> omega
  rw [sshiftRight_of_msb_false _ 3 hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem lsr61_small_zero {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n >>> 61 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem lsl3_small {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  omega

private theorem mask_f8_bit (j : Fin 64) (h : 3 ≤ j.val) :
    (0xfffffffffffffff8#64 : BitVec 64)[j.val] = true := by
  revert j h; decide

private theorem assign_aligned_byte_len {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 60) :
    ((BitVec.ofNat 64 (8 * n) - 8#64) &&& 0xfffffffffffffff8#64) + 8#64 =
      BitVec.ofNat 64 (8 * n) := by
  have hsub : BitVec.ofNat 64 (8 * n) - 8#64 = BitVec.ofNat 64 (8 * (n - 1)) := by
    have hadd : BitVec.ofNat 64 (8 * (n - 1)) + 8#64 = BitVec.ofNat 64 (8 * n) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [← hadd]; bv_omega
  rw [hsub]
  have hand : BitVec.ofNat 64 (8 * (n - 1)) &&& 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (8 * (n - 1)) := by
    rw [← lsl3_small (n := n - 1) (by omega)]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    by_cases h3 : i < 3
    · simp [show ¬(3 ≤ i) by omega]
    · have hm : (0xfffffffffffffff8#64 : BitVec 64)[i] = true :=
        mask_f8_bit ⟨i, hi⟩ (show 3 ≤ i by omega)
      rw [hm, Bool.and_true]
  rw [hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_ule_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ult_ofNat_zero {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (0#64 : BitVec 64) = false := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  simp

private theorem encodeLE_w128_zero :
    Val.encodeLE MemW.w128 (Val.v128 0#128) = leBytes64 0#64 ++ leBytes64 0#64 := by
  decide

private theorem ptsToU64_pair_eq_w128 (p v0 v1 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) =
      ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1)
    (by simp)
  simpa [ptsToU64] using h.symm

private theorem ptsTo_w64_cons {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8) {p : BitVec 64} {dq : Dfrac} {x : α} {rest : List α}
    (hbnd : 8 * (rest.length + 1) ≤ 2 ^ 64) :
    ptsTo p dq ((x :: rest).flatMap elemBytes) =
      (ptsTo p dq (elemBytes x) ∗ ptsTo (p + 8#64) dq (rest.flatMap elemBytes)) := by
  simp only [List.flatMap_cons]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
    (by rw [hLen x, flatMap_length_pod8 hLen]; omega)
  rw [hLen x] at h
  exact h

private theorem ptsToUninit_w64_cons {p : BitVec 64} {k : Nat} (hk : 8 * (k + 1) ≤ 2 ^ 64) :
    ptsToUninit p (8 * (k + 1)) = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) (8 * k)) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, ptsToUninit_add (by omega)]

private theorem ptsTo_snoc_pod8 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8) {p : BitVec 64} {dq : Dfrac} {done : List α} {x : α}
    (hbnd : 8 * (done.length + 1) ≤ 2 ^ 64) :
    (ptsTo p dq (done.flatMap elemBytes) ∗
      ptsTo (p + BitVec.ofNat 64 (8 * done.length)) dq (elemBytes x)) =
      ptsTo p dq ((done ++ [x]).flatMap elemBytes) := by
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := done.flatMap elemBytes) (bs2 := elemBytes x)
    (by rw [flatMap_length_pod8 hLen, hLen x]; omega)
  rw [flatMap_length_pod8 hLen] at h
  exact h.symm

/-- 8-byte word-copy loop at `B11` (`0xfc..0x10c`): copies `remXs` (non-empty) from `src0`
    into uninitialized memory at `dst0`, advancing `end` and `dst` in lockstep by `8 * remXs.length`
    and jumping to `B12 [vecPtr, dst0 + 8 * remXs.length]`. -/
private theorem vecPod8Assign_b11_loop {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8)
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {vecPtr src0 dst0 : BitVec 64} {dq : Dfrac} {xs : List α}
    {F : SepProp}
    (hne : 0 < xs.length) (hxs64 : 8 * xs.length < 2 ^ 64)
    (hCont :
      (ptsTo src0 dq (xs.flatMap elemBytes) ∗ ptsTo dst0 .full (xs.flatMap elemBytes) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased vecPod8AssignProg ext cfg onExit) .erased ext cfg
          vecPod8AssignWithSize_l2 ab post tailPost onExit 12
          [.int .w64 vecPtr, .int .w64 (dst0 + BitVec.ofNat 64 (8 * xs.length))]) :
    (ptsTo src0 dq (xs.flatMap elemBytes) ∗ ptsToUninit dst0 (8 * xs.length) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecPod8AssignProg ext cfg onExit) .erased ext cfg
        vecPod8AssignWithSize_l2 ab post tailPost onExit 11
        [.int .w64 vecPtr, .int .w64 (src0 + BitVec.ofNat 64 (8 * xs.length)),
         .int .w64 dst0, .int .w64 dst0, .int .w64 src0] := by
  have hgen : ∀ (rem : List α) (done : List α),
      0 < rem.length → done ++ rem = xs →
      (ptsTo src0 dq (done.flatMap elemBytes) ∗
        ptsTo (src0 + BitVec.ofNat 64 (8 * done.length)) dq (rem.flatMap elemBytes) ∗
        ptsTo dst0 .full (done.flatMap elemBytes) ∗
        ptsToUninit (dst0 + BitVec.ofNat 64 (8 * done.length)) (8 * rem.length) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecPod8AssignProg ext cfg onExit) .erased ext cfg
        vecPod8AssignWithSize_l2 ab post tailPost onExit 11
        [.int .w64 vecPtr, .int .w64 (src0 + BitVec.ofNat 64 (8 * xs.length)),
         .int .w64 (dst0 + BitVec.ofNat 64 (8 * done.length)),
         .int .w64 (dst0 + BitVec.ofNat 64 (8 * done.length)),
         .int .w64 (src0 + BitVec.ofNat 64 (8 * done.length))] := by
    intro rem
    induction rem with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro done _ hEq
      have hTotLen : done.length + (rest.length + 1) = xs.length := by
        have := congrArg List.length hEq; simp at this; omega
      rw [ptsTo_w64_cons hLen (by omega), List.length_cons, ptsToUninit_w64_cons (by omega)]
      have hElemBytesLen : (elemBytes x).length = MemW.w64.bytes := hLen x
      have hRound : Val.encodeLE MemW.w64 (Val.decodeLE MemW.w64 (elemBytes x)) = elemBytes x :=
        Val.encodeLE_decodeLE MemW.w64 hElemBytesLen
      prog_steps_block
      have hSrcNext : src0 + BitVec.ofNat 64 (8 * done.length) + 8#64 =
          src0 + BitVec.ofNat 64 (8 * (done.length + 1)) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_nat_add,
          show 8 * done.length + 8 = 8 * (done.length + 1) by omega]
      have hDstNext : dst0 + BitVec.ofNat 64 (8 * done.length) + 8#64 =
          dst0 + BitVec.ofNat 64 (8 * (done.length + 1)) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_nat_add,
          show 8 * done.length + 8 = 8 * (done.length + 1) by omega]
      rw [hSrcNext, hDstNext]
      cases rest with
      | nil =>
        have hEnd : src0 + BitVec.ofNat 64 (8 * (done.length + 1)) =
            src0 + BitVec.ofNat 64 (8 * xs.length) := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hTotLen; omega)
        have hCond : (src0 + BitVec.ofNat 64 (8 * (done.length + 1)) !=
            src0 + BitVec.ofNat 64 (8 * xs.length)) = false := by
          rw [hEnd, bne_self_eq_false]
        prog_branch_false by exact hCond
        have hDone : done ++ [x] = xs := by simpa using hEq
        have hS := ptsTo_snoc_pod8 hLen (p := src0) (dq := dq) (done := done) (x := x) (by omega)
        have hD := ptsTo_snoc_pod8 hLen (p := dst0) (dq := .full) (done := done) (x := x) (by omega)
        rw [hDone] at hS hD
        have hDstEnd : dst0 + BitVec.ofNat 64 (8 * (done.length + 1)) =
            dst0 + BitVec.ofNat 64 (8 * xs.length) := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hTotLen; omega)
        rw [hDstEnd]
        refine Entails.trans ?_ hCont
        rw [← hS, ← hD, hRound]
        simp only [List.flatMap_nil, ptsTo_nil, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
        sep_perm
      | cons x2 rest2 =>
        have hNe : src0 + BitVec.ofNat 64 (8 * (done.length + 1)) ≠
            src0 + BitVec.ofNat 64 (8 * xs.length) := by
          intro h
          have := (bv64_add_eq_iff (p := src0) (by omega) hxs64).mp h
          simp at hTotLen; omega
        have hCond : (src0 + BitVec.ofNat 64 (8 * (done.length + 1)) !=
            src0 + BitVec.ofNat 64 (8 * xs.length)) = true := bne_iff_ne.mpr hNe
        prog_branch_true by exact hCond
        have hS := ptsTo_snoc_pod8 hLen (p := src0) (dq := dq) (done := done) (x := x) (by omega)
        have hD := ptsTo_snoc_pod8 hLen (p := dst0) (dq := .full) (done := done) (x := x) (by omega)
        have hNext := ih (done ++ [x]) (by simp) (by simpa [List.append_assoc] using hEq)
        simp only [List.length_append, List.length_singleton] at hNext
        refine Entails.trans ?_ hNext
        rw [← hS, ← hD, hRound]
        sep_perm
  have h0 := hgen xs [] hne rfl
  simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero, ptsTo_nil, BitVec.add_zero] at h0
  exact Entails.trans (by sep_perm) h0

/-! ## 4. Empty-Vector Template Proof (`_Znwm` + `memcpy` only) -/

private theorem vecPod8AssignEmptyExt_has_new (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecPod8AssignEmptyExt pl entry block allocPre allocPost dqSrc srcBs) 1 2
      (v4Pod8NewSpec allocPre allocPost block srcBs.length) := by
  unfold vecPod8AssignEmptyExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 2 _ ())

private theorem vecPod8AssignEmptyExt_has_memcpy (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecPod8AssignEmptyExt pl entry block allocPre allocPost dqSrc srcBs) 2 3
      (v4Pod8MemcpyUninitSpec dqSrc srcBs) := by
  unfold vecPod8AssignEmptyExt
  exact Arm64EnvCtx.withCallFam_self _ 2 3 (fun _ : Unit => v4Pod8MemcpyUninitSpec dqSrc srcBs) ()

private theorem vecPod8AssignEmpty_callSpec_wp
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp}
    {allocPre allocPost : SepProp}
    {dqSrc : Dfrac} {srcBs : List (BitVec 8)} {newStack : Nat} :
    let ext := vecPod8AssignEmptyExt pl entry block allocPre allocPost dqSrc srcBs
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 4 0
        (vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs (64 + newStack))).pre args ⊢
      wpProgCall arm64V4Arch .erased vecPod8AssignProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        4 0 args
        ((V4CallSpec.ofCallSpecExact 0 4 0
          (vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs
            (64 + newStack))).post args) := by
  intro ext args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod8AssignEmptyCallSpec, CallSpec.fn4_void]
  refine matchGprList_elim 4 args _
    (fun a => wpProgCall arm64V4Arch .erased vecPod8AssignProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 4 a fun xs => matchGprList 0 rets fun _ =>
        (∃ₛ newBuf : BitVec 64,
          ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + srcBs.length < 2 ^ 63⌝ ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0) .full newBuf ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0 + 8#64) .full
            (newBuf + BitVec.ofNat 64 srcBs.length) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0 + 16#64) .full
            (newBuf + BitVec.ofNat 64 srcBs.length) ∗
          ptsTo newBuf .full srcBs ∗
          block newBuf srcBs.length) ∗
        ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1) dqSrc srcBs ∗
        allocPost))
    fun argList hLen => ?_
  rcases argList with _ | ⟨vecPtr, _ | ⟨firstPtr, _ | ⟨lastPtr, _ | ⟨nBV, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hMod8, hGe8, hLt63, hLast, hN, hVecB, hFirstB⟩ => ?_
  subst hLast; subst hN
  let n : Nat := srcBs.length / 8
  have hBytesEq : srcBs.length = 8 * n := by omega
  have hnPos : 1 ≤ n := by omega
  have hnLt60 : n < 2 ^ 60 := by omega
  prog_inline; intro ab _
  -- B0: load capPtr=0, bufPtr=0; compare n <= (0 - 0) asr 3 -> false -> B1
  prog_steps_block
  have hUle0 : (BitVec.ofNat 64 (srcBs.length / 8)).ule 0#64 = false := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      bv64_ule_ofNat (by omega) (by omega)]
    simp [show ¬(srcBs.length / 8 ≤ 0) by omega]
  prog_branch_false by
    simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 3 = 0#64 by decide, hUle0]
  -- B1: bufPtr == 0 reduces statically -> B3; B3: n >>> 61 != 0 -> false -> B4
  prog_steps_block
  prog_steps_block
  prog_branch_false by rw [lsr61_small_zero (by omega)]; simp
  -- B4: recommend(n) with capPtr = 0 gives n, n >>> 61 != 0 -> false -> B5
  prog_steps_block
  have hUlt0 : BitVec.ult (BitVec.ofNat 64 (srcBs.length / 8)) (0#64 : BitVec 64) = false :=
    bv64_ult_ofNat_zero (by omega)
  prog_branch_false by
    simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 2 = 0#64 by decide,
      hUlt0, Bool.false_eq_true, ↓reduceIte,
      show (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 = true by decide,
      lsr61_small_zero (by omega : srcBs.length / 8 < 2 ^ 61), bne_self_eq_false]
  -- B5: x0 = n <<< 3 = 8 * n = srcBs.length; call _Znwm
  prog_steps_block
  have hLsl : (if (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 then
      if (BitVec.ofNat 64 (srcBs.length / 8)).ult (BitVec.sshiftRight (0#64 : BitVec 64) 2) then
        BitVec.sshiftRight (0#64 : BitVec 64) 2
      else BitVec.ofNat 64 (srcBs.length / 8)
    else 0x1fffffffffffffff#64) <<< (3 : Nat) = BitVec.ofNat 64 srcBs.length := by
    simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 2 = 0#64 by decide,
      hUlt0, Bool.false_eq_true, ↓reduceIte,
      show (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 = true by decide]
    rw [lsl3_small (by omega), ← hBytesEq]
  prog_ext_call! (vecPod8AssignEmptyExt_has_new pl entry block allocPre allocPost dqSrc srcBs) => newBuf
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNbNe, hNb63⟩ => ?_
  -- B5 remainder: store newBuf, newBuf, newBuf + srcBs.length; check first == last -> false -> B6
  prog_steps_block
  rw [hLsl]
  have hFirstNeLast : (firstPtr == firstPtr + BitVec.ofNat 64 srcBs.length) = false := by
    apply beq_false_of_ne; intro h
    have := (bv64_add_eq_iff (p := firstPtr) (a := 0) (b := srcBs.length) (by omega) (by omega)).mp
      (by simpa using h)
    omega
  prog_branch_false by exact hFirstNeLast
  -- B6: compute aligned byte length = srcBs.length; call memcpy(newBuf, firstPtr, srcBs.length)
  prog_steps_block
  have hMcLen : ((firstPtr + BitVec.ofNat 64 srcBs.length - firstPtr - 8#64) &&&
      0xfffffffffffffff8#64) + 8#64 = BitVec.ofNat 64 srcBs.length := by
    rw [bv64_sub_add_cancel, hBytesEq]
    exact assign_aligned_byte_len hnPos hnLt60
  prog_ext_call! (vecPod8AssignEmptyExt_has_memcpy pl entry block allocPre allocPost dqSrc srcBs) => _mc
  · rw [hMcLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : srcBs.length < 2 ^ 64)]
    exact ⟨rfl, by omega, hFirstB⟩
  simp only [sepConj_assoc]
  -- B6 -> B7 -> B15 -> ret
  prog_steps_block
  prog_steps_block
  prog_steps_block
  simp only [matchGprList, hMcLen]
  have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
    fun _ _ => rfl
  simp only [hEnc64]
  refine Entails.trans (by
    sep_frame : _ ⊢
      (ptsToU64 vecPtr .full newBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 srcBs.length) ∗
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 srcBs.length) ∗
        ptsTo newBuf .full srcBs ∗
        block newBuf srcBs.length) ∗
      ptsTo firstPtr dqSrc srcBs ∗ allocPost) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ newBuf)
  exact pure_sepConj_intro_left ⟨hNbNe, hNb63⟩ Entails.rfl

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for LLVM 22 `libc++` 8-byte POD
    `std::__1::vector<T>::__assign_with_size` starting from an empty vector (`0, 0, 0`),
    requiring only `_Znwm`, `memcpy`, and live veneers (`VecPod8AssignLiveVeneersLoaded`). -/
theorem libcxx_vecPod8_assign_with_size_empty_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack))
    (hMemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs (64 + newStack)) := by
  let entry := pl.atomAddr real.id
  let ext := vecPod8AssignEmptyExt pl entry block allocPre allocPost dqSrc srcBs
  let stackOf := vecPod8AssignEmptyStackOf newStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    vecPod8AssignEmptyExt_sound hNew hMemcpy
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 0) (sn := 64 + newStack)
    (fn := vecPod8AssignWithSize_l2)
    (spec := vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs (64 + newStack))
    hExt vecPod8Assign_lk0 rfl (Nat.le_refl _)
    (vecPod8Assign_lower_liveVeneers hMatch hCode hVen rfl rfl
      ⟨Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩ rfl)
    vecPod8AssignEmpty_callSpec_wp

/-- Placement-generic `AbiCallOk` contract for empty-vector 8-byte POD
    `std::__1::vector<T>::__assign_with_size` using live veneers. -/
theorem libcxx_vecPod8_assign_with_size_empty_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack))
    (hMemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignEmptySpec block allocPre allocPost dqSrc srcBs (64 + newStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_empty_liveVeneers_fnSpecAt hMatch block allocPre allocPost
      dqSrc srcBs newStack hCode hVen hNew hMemcpy)

/-- Placement-generic `FnSpecAt` contract for empty-vector 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_empty_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack))
    (hMemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignEmptyCallSpec block allocPre allocPost dqSrc srcBs (64 + newStack)) :=
  libcxx_vecPod8_assign_with_size_empty_liveVeneers_fnSpecAt hMatch block allocPre allocPost
    dqSrc srcBs newStack hCode
    (Entails.trans hVen vecPod8AssignLiveVeneersLoaded_of_atomVeneersLoaded)
    hNew hMemcpy

/-- Placement-generic `AbiCallOk` contract for empty-vector 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_empty_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec allocPre allocPost block srcBs.length newStack))
    (hMemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignEmptySpec block allocPre allocPost dqSrc srcBs (64 + newStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_empty_fnSpecAt hMatch block allocPre allocPost
      dqSrc srcBs newStack hCode hVen hNew hMemcpy)

end -- public section

/-! ## 5. General Template Proof (All Branches over `CxxVecAtPtr`) -/

private theorem vecPod8AssignExt_has_del (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap n : Nat) (hGrow : cap < n) (hCapNe : cap ≠ 0) :
    arm64V4Arch.hasCall (vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap n) 0 1
      (v4Pod8DeleteSpec allocPre allocMid block bufPtr (8 * cap)) := by
  unfold vecPod8AssignExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 0 1 _ (PLift.up ⟨hGrow, hCapNe⟩))))

private theorem vecPod8AssignExt_has_new (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap n : Nat) (hGrow : cap < n) :
    arm64V4Arch.hasCall (vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap n) 1 2
      (v4Pod8NewSpec allocMid allocPost block (8 * n)) := by
  unfold vecPod8AssignExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 2 _ (PLift.up hGrow)))

private theorem vecPod8AssignExt_has_memcpy (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap n : Nat) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap n) 2 3
      (v4Pod8MemcpyUninitSpec dq srcBs) := by
  unfold vecPod8AssignExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ (dq, srcBs))

private theorem vecPod8AssignExt_has_memmove (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap n : Nat) (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap n) 3 3
      (v4Pod8MemmoveSpec dq dstBs srcBs) := by
  unfold vecPod8AssignExt
  exact Arm64EnvCtx.withCallFam_self _ 3 3
    (fun p : Dfrac × List (BitVec 8) × List (BitVec 8) => v4Pod8MemmoveSpec p.1 p.2.1 p.2.2)
    (dq, dstBs, srcBs)

private theorem pack_cxxVecAtPtr_pod8 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    {block : BitVec 64 → Nat → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {xs : List α}
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcapNe : cap ≠ 0) (hle : xs.length ≤ cap) (hbufNe : bufPtr ≠ 0#64)
    (hbuf63 : bufPtr.toNat + 8 * cap < 2 ^ 63) :
    (ptsToU64 vecPtr .full bufPtr ∗
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
      ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length)) ∗
      block bufPtr (8 * cap)) ⊢
      CxxVecAtPtr block 8 elemRep vecPtr cap bufPtr xs := by
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hcapNe, ↓reduceIte]
  refine pure_sepConj_intro_left hvec ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 vecPtr .full bufPtr ∗
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
      (ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length)) ∗
        block bufPtr (8 * cap))) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_intro_left ⟨hle, hbufNe, hbuf63⟩ ?_
  refine sepConj_mono_left _ ?_
  exact ptsTo_to_cxxElemsAt_pod8 hElemLen hElemFrom bufPtr xs (by omega)

private theorem pack_cxxVecAtPtr_pod8_empty {α : Type}
    {elemRep : BitVec 64 → α → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {vecPtr : BitVec 64}
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢
      CxxVecAtPtr block 8 elemRep vecPtr 0 0#64 [] := by
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [↓reduceIte, List.length_nil, Nat.mul_zero, BitVec.add_zero, true_and,
    pure_true, sepConj_emp]
  exact pure_sepConj_intro_left hvec Entails.rfl

private theorem vecPod8Assign_grow_b3_wp {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {allocPre allocMid allocPost : SepProp}
    {vecPtr bufPtr firstPtr : BitVec 64} {cap : Nat}
    {dqSrc : Dfrac} {srcXs : List α}
    (hVec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hFirstB : firstPtr.toNat + 8 * srcXs.length ≤ 2 ^ 64)
    (hSrcLt : srcXs.length < 2 ^ 60)
    (hGrow : cap < srcXs.length) :
    let ext := vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length
    let post : List Val → SepProp := fun rs =>
      matchGprList 0 rs fun _ =>
        (∃ₛ newBuf : BitVec 64,
          CxxVecAtPtr block 8 elemRep vecPtr
            (vecPod8AssignCap cap srcXs.length) newBuf srcXs) ∗
        ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
        allocPost
    (ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
      allocMid) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecPod8AssignProg ext cfg onExit) .erased ext cfg
        vecPod8AssignWithSize_l2 ab post tailPost onExit 3
        [.int .w64 (BitVec.ofNat 64 srcXs.length), .int .w64 vecPtr,
         .int .w64 (firstPtr + BitVec.ofNat 64 (8 * srcXs.length)),
         .int .w64 0#64, .int .w64 firstPtr] := by
  intro ext post
  have hnPos : 1 ≤ srcXs.length := by omega
  -- B3: n >>> 61 != 0 -> false -> B4
  prog_steps_block
  prog_branch_false by rw [lsr61_small_zero (by omega)]; simp
  -- B4: recommend(n) with capPtr = 0 gives n; n >>> 61 != 0 -> false -> B5
  prog_steps_block
  have hUlt0 : BitVec.ult (BitVec.ofNat 64 srcXs.length) (0#64 : BitVec 64) = false :=
    bv64_ult_ofNat_zero (by omega)
  prog_branch_false by
    simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 2 = 0#64 by decide,
      hUlt0, Bool.false_eq_true, ↓reduceIte,
      show (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 = true by decide,
      lsr61_small_zero (by omega : srcXs.length < 2 ^ 61), bne_self_eq_false]
  -- B5: x0 = n <<< 3 = 8 * n; call _Znwm
  prog_steps_block
  have hLsl : (if (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 then
      if (BitVec.ofNat 64 srcXs.length).ult (BitVec.sshiftRight (0#64 : BitVec 64) 2) then
        BitVec.sshiftRight (0#64 : BitVec 64) 2
      else BitVec.ofNat 64 srcXs.length
    else 0x1fffffffffffffff#64) <<< (3 : Nat) = BitVec.ofNat 64 (8 * srcXs.length) := by
    simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 2 = 0#64 by decide,
      hUlt0, Bool.false_eq_true, ↓reduceIte,
      show (0#64 : BitVec 64).ult 0x7ffffffffffffff8#64 = true by decide]
    exact lsl3_small (by omega)
  prog_ext_call! (vecPod8AssignExt_has_new pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length hGrow) => newBuf
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNbNe, hNb63⟩ => ?_
  -- B5 remainder: write header; check first == last -> false -> B6
  prog_steps_block
  rw [hLsl]
  have hFirstNeLast : (firstPtr == firstPtr + BitVec.ofNat 64 (8 * srcXs.length)) = false := by
    apply beq_false_of_ne; intro h
    have := (bv64_add_eq_iff (p := firstPtr) (a := 0) (b := 8 * srcXs.length) (by omega) (by omega)).mp
      (by simpa using h)
    omega
  prog_branch_false by exact hFirstNeLast
  -- B6: call memcpy(newBuf, firstPtr, 8 * srcXs.length)
  prog_steps_block
  have hMcLen : ((firstPtr + BitVec.ofNat 64 (8 * srcXs.length) - firstPtr - 8#64) &&&
      0xfffffffffffffff8#64) + 8#64 = BitVec.ofNat 64 (8 * srcXs.length) := by
    rw [bv64_sub_add_cancel]
    exact assign_aligned_byte_len hnPos hSrcLt
  rw [show ptsToUninit newBuf (8 * srcXs.length) =
      ptsToUninit newBuf (srcXs.flatMap elemBytes).length by rw [flatMap_length_pod8 hElemLen]]
  prog_ext_call! (vecPod8AssignExt_has_memcpy pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length dqSrc (srcXs.flatMap elemBytes)) => _mc
  · rw [flatMap_length_pod8 hElemLen, hMcLen, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * srcXs.length < 2 ^ 64)]
    exact ⟨rfl, by omega, hFirstB⟩
  simp only [sepConj_assoc]
  -- B6 -> B7 -> B15 -> ret
  prog_steps_block
  prog_steps_block
  prog_steps_block
  dsimp only [post, matchGprList]
  have hCapEq : vecPod8AssignCap cap srcXs.length = srcXs.length := by
    unfold vecPod8AssignCap; simp [show ¬(srcXs.length ≤ cap) by omega]
  rw [hCapEq]
  have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
    fun _ _ => rfl
  simp only [hEnc64, hMcLen]
  have hPack := pack_cxxVecAtPtr_pod8 hElemLen hElemFrom (block := block) (vecPtr := vecPtr)
    (bufPtr := newBuf) (cap := srcXs.length) (xs := srcXs)
    hVec (by omega) (Nat.le_refl _) hNbNe hNb63
  simp only [Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj] at hPack
  refine Entails.trans (by
    sep_frame : _ ⊢
      (ptsToU64 vecPtr .full newBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * srcXs.length)) ∗
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * srcXs.length)) ∗
        ptsTo newBuf .full (srcXs.flatMap elemBytes) ∗
        block newBuf (8 * srcXs.length)) ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocPost) ?_
  refine sepConj_mono_left _ ?_
  exact Entails.trans hPack
    (sepExists_intro (fun b => CxxVecAtPtr block 8 elemRep vecPtr srcXs.length b srcXs) newBuf)

private theorem vecPod8AssignWithSize_callSpec_wp {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp}
    {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap : Nat} {xs : List α}
    {dqSrc : Dfrac} {srcXs : List α} {newStack deleteStack : Nat}
    (hNoGrow : srcXs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < srcXs.length → cap = 0 → allocPre ⊢ allocMid) :
    let ext := vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 4 0
        (vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
          bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack))).pre args ⊢
      wpProgCall arm64V4Arch .erased vecPod8AssignProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        4 0 args
        ((V4CallSpec.ofCallSpecExact 0 4 0
          (vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
            bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack))).post args) := by
  intro ext args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod8AssignWithSizeCallSpec, CallSpec.fn4_void]
  refine matchGprList_elim 4 args _
    (fun a => wpProgCall arm64V4Arch .erased vecPod8AssignProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 4 a fun xs' => matchGprList 0 rets fun _ =>
        (∃ₛ newBuf : BitVec 64,
          CxxVecAtPtr block 8 elemRep (CallSpec.a64 (xs'.map AbiVal.gpr) 0)
            (vecPod8AssignCap cap srcXs.length) newBuf srcXs) ∗
        ptsTo (CallSpec.a64 (xs'.map AbiVal.gpr) 1) dqSrc (srcXs.flatMap elemBytes) ∗
        allocPost))
    fun argList hLen => ?_
  rcases argList with _ | ⟨vecPtr, _ | ⟨firstPtr, _ | ⟨lastPtr, _ | ⟨nBV, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLast, hN, hFirstB, hSrcLt⟩ => ?_
  subst hLast; subst hN
  conv => lhs; unfold CxxVecAtPtr CxxVecBufOwn
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 vecPtr .full bufPtr ∗
        ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
        ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
        (if cap = 0 then ⌜xs = [] ∧ bufPtr = 0#64⌝
         else ⌜xs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 8 * cap < 2 ^ 63⌝ ∗
           CxxElemsAt 8 elemRep bufPtr xs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length)) ∗
           block bufPtr (8 * cap)) ∗
        ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
        allocPre)) ?_
  refine pure_sepConj_elim_left fun hVec => ?_
  prog_inline; intro ab _
  by_cases hCap0 : cap = 0
  · -- Case `cap = 0`: `xs = []` and `bufPtr = 0#64`
    subst hCap0
    simp only [↓reduceIte, Nat.mul_zero, BitVec.add_zero]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜xs = [] ∧ bufPtr = 0#64⌝ ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full bufPtr ∗
          ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
          allocPre)) ?_
    refine pure_sepConj_elim_left fun ⟨hXsNil, hBuf0⟩ => ?_
    subst hXsNil; subst hBuf0
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]
    prog_steps_block
    by_cases hSrc0 : srcXs.length = 0
    · -- Subcase `cap = 0, srcXs = []`: B0 -> B8 -> B13 (0-byte memmove) -> B14 -> B15 -> ret
      have hSrcNil : srcXs = [] := List.eq_nil_of_length_eq_zero hSrc0
      subst hSrcNil
      simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.flatMap_nil]
      prog_branch_true by decide
      -- B8: n <= len (0 <= 0) -> true -> B13
      prog_steps_block
      prog_branch_true by decide
      -- B13: 0-byte memmove(0, firstPtr, 0)
      prog_steps_block
      have hPre0 : ∀ P : SepProp, P ⊢ ptsTo (0#64 : BitVec 64) .full [] ∗ ptsTo firstPtr dqSrc [] ∗ P := by
        intro P; simp only [ptsTo_nil, emp_sepConj]; exact Entails.rfl
      refine Entails.trans (hPre0 _) ?_
      prog_ext_call! (vecPod8AssignExt_has_memmove pl entry block allocPre allocMid allocPost 0#64 0 0 dqSrc [] []) => _mm0
      · simp only [BitVec.sub_self, List.length_nil, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.add_zero, true_and]
        exact ⟨by omega, by omega⟩
      -- B13 -> B14 -> B15 -> ret
      prog_steps_block
      prog_steps_block
      prog_steps_block
      simp only [BitVec.sub_self, matchGprList]
      have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
        fun _ _ => rfl
      simp only [hEnc64]
      have hCapEq : vecPod8AssignCap 0 0 = 0 := rfl
      rw [hCapEq]
      refine Entails.trans (by
        sep_frame : _ ⊢
          (ptsToU64 vecPtr .full 0#64 ∗
            ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64) ∗
          ptsTo firstPtr dqSrc [] ∗ allocPre) ?_
      refine sepConj_mono ?_ (sepConj_mono_right _ (hNoGrow (Nat.le_refl 0)))
      exact Entails.trans (pack_cxxVecAtPtr_pod8_empty (elemRep := elemRep) (block := block) hVec)
        (sepExists_intro (fun b => CxxVecAtPtr block 8 elemRep vecPtr 0 b []) 0#64)
    · -- Subcase `cap = 0, srcXs.length > 0`: B0 -> B1 -> B3 (grow without delete)
      have hGrow : 0 < srcXs.length := by omega
      have hUle0 : (BitVec.ofNat 64 srcXs.length).ule 0#64 = false := by
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          bv64_ule_ofNat (by omega) (by omega)]
        simp [show ¬(srcXs.length ≤ 0) by omega]
      prog_branch_false by
        simp only [show BitVec.sshiftRight (0#64 : BitVec 64) 3 = 0#64 by decide, hUle0]
      -- B1: bufPtr == 0 reduces statically -> B3
      prog_steps_block
      have hStepMid := hZeroCap hGrow rfl
      have hPrep :
          (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
            ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocPre) ⊢
          (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
            ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocMid) :=
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ hStepMid)))
      refine Entails.trans (by sep_perm) (Entails.trans hPrep ?_)
      exact vecPod8Assign_grow_b3_wp hElemLen hElemFrom hVec hFirstB hSrcLt hGrow
  · -- Case `cap ≠ 0`: unpack `xs.length ≤ cap`, `bufPtr ≠ 0`, `bufPtr.toNat + 8 * cap < 2 ^ 63`
    simp only [hCap0, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜xs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 8 * cap < 2 ^ 63⌝ ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
          CxxElemsAt 8 elemRep bufPtr xs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length)) ∗
          block bufPtr (8 * cap) ∗
          ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
          allocPre)) ?_
    refine pure_sepConj_elim_left fun ⟨hLenLeCap, hBufNe, hBuf63⟩ => ?_
    have hCapLt60 : cap < 2 ^ 60 := by omega
    have hLenLt60 : xs.length < 2 ^ 60 := by omega
    -- Collapse `CxxElemsAt 8 elemRep bufPtr xs` to `ptsTo bufPtr .full (xs.flatMap elemBytes)`
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (cxxElemsAt_pod8_to_ptsTo hElemLen hElemTo bufPtr xs (by omega)))))) ?_
    -- B0: compare n <= cap
    prog_steps_block
    have hCapDiff : bufPtr + BitVec.ofNat 64 (8 * cap) - bufPtr = BitVec.ofNat 64 (8 * cap) :=
      bv64_sub_add_cancel bufPtr (8 * cap)
    have hCapAshr : BitVec.sshiftRight (BitVec.ofNat 64 (8 * cap)) 3 = BitVec.ofNat 64 cap :=
      ashr_mul8_3 hCapLt60
    have hUleCap : (BitVec.ofNat 64 srcXs.length).ule (BitVec.ofNat 64 cap) =
        decide (srcXs.length ≤ cap) :=
      bv64_ule_ofNat (by omega) (by omega)
    by_cases hFits : srcXs.length ≤ cap
    · -- Path B: IN-PLACE (`srcXs.length ≤ cap`) -> B8
      prog_branch_true by rw [hCapDiff, hCapAshr, hUleCap]; simp [hFits]
      prog_steps_block
      have hLenDiff : bufPtr + BitVec.ofNat 64 (8 * xs.length) - bufPtr =
          BitVec.ofNat 64 (8 * xs.length) :=
        bv64_sub_add_cancel bufPtr (8 * xs.length)
      have hLenAshr : BitVec.sshiftRight (BitVec.ofNat 64 (8 * xs.length)) 3 =
          BitVec.ofNat 64 xs.length :=
        ashr_mul8_3 hLenLt60
      have hUleLen : (BitVec.ofNat 64 srcXs.length).ule (BitVec.ofNat 64 xs.length) =
          decide (srcXs.length ≤ xs.length) :=
        bv64_ule_ofNat (by omega) (by omega)
      by_cases hLeLen : srcXs.length ≤ xs.length
      · -- Sub-path B1: `srcXs.length ≤ xs.length` -> B13 (memmove) -> B14 -> B15 -> ret
        prog_branch_true by rw [hLenDiff, hLenAshr, hUleLen]; simp [hLeLen]
        prog_steps_block
        -- Split old buffer bytes at `8 * srcXs.length`
        have hOldSplit : ptsTo bufPtr .full (xs.flatMap elemBytes) =
            (ptsTo bufPtr .full ((xs.take srcXs.length).flatMap elemBytes) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) .full
                ((xs.drop srcXs.length).flatMap elemBytes)) := by
          have h1 : xs.flatMap elemBytes =
              (xs.take srcXs.length).flatMap elemBytes ++
              (xs.drop srcXs.length).flatMap elemBytes := by
            rw [← List.flatMap_append, List.take_append_drop]
          rw [h1, ptsTo_append (by
            rw [flatMap_length_pod8 hElemLen, flatMap_length_pod8 hElemLen,
              List.length_take, List.length_drop]; omega)]
          rw [flatMap_length_pod8 hElemLen, List.length_take, Nat.min_eq_left hLeLen]
        rw [hOldSplit]
        prog_ext_call! (vecPod8AssignExt_has_memmove pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length dqSrc
            ((xs.take srcXs.length).flatMap elemBytes) (srcXs.flatMap elemBytes)) => _mm1
        · rw [bv64_sub_add_cancel, flatMap_length_pod8 hElemLen, flatMap_length_pod8 hElemLen,
            List.length_take, Nat.min_eq_left hLeLen,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * srcXs.length < 2 ^ 64)]
          exact ⟨rfl, rfl, by omega, hFirstB⟩
        -- B13 -> B14 (reclaim dropped tail `[bufPtr + 8*n .. bufPtr + 8*len)` into uninit before B14 store)
        prog_steps_block
        have hTailReclaim :
            (ptsTo (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) .full
                ((xs.drop srcXs.length).flatMap elemBytes) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length))) ⊢
              |==> ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * srcXs.length))
                (8 * (cap - srcXs.length)) := by
          have hTailLen : ((xs.drop srcXs.length).flatMap elemBytes).length =
              8 * (xs.length - srcXs.length) := by
            rw [flatMap_length_pod8 hElemLen, List.length_drop]
          have hAdj : bufPtr + BitVec.ofNat 64 (8 * srcXs.length) +
              BitVec.ofNat 64 ((xs.drop srcXs.length).flatMap elemBytes).length =
              bufPtr + BitVec.ofNat 64 (8 * xs.length) := by
            rw [hTailLen, bv64_add_nat_add]; congr 1
            exact congrArg (BitVec.ofNat 64) (by omega)
          rw [← hAdj, show 8 * (cap - xs.length) =
              8 * (cap - srcXs.length) - ((xs.drop srcXs.length).flatMap elemBytes).length by
                rw [hTailLen]; omega]
          exact AtomSep.IPM.ptsTo_reclaim_vec_prefix (cap := 8 * (cap - srcXs.length))
            (by rw [hTailLen]; omega) (by omega)
        refine Entails.trans (by
          sep_perm : _ ⊢
            (ptsTo (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) .full
                ((xs.drop srcXs.length).flatMap elemBytes) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length))) ∗
            (ptsToU64 vecPtr .full bufPtr ∗
              ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * xs.length)) ∗
              ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
              ptsTo bufPtr .full (srcXs.flatMap elemBytes) ∗
              block bufPtr (8 * cap) ∗
              ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
              allocPre ∗
              ⌜_mm1 = bufPtr⌝)) ?_
        refine Entails.trans (sepConj_mono_left _ hTailReclaim) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine Entails.trans (bupd_mono ?_)
          (wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fn := vecPod8AssignWithSize_l2)
            (blkId := 14) (fuel := 2) (postBupd := false)
            (by intro h; cases h) (by decide))
        -- B14 -> B15 -> ret
        prog_steps_block
        prog_steps_block
        simp only [bv64_sub_add_cancel, matchGprList]
        have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
          fun _ _ => rfl
        simp only [hEnc64]
        have hCapEq : vecPod8AssignCap cap srcXs.length = cap := by
          unfold vecPod8AssignCap; simp [hFits]
        rw [hCapEq]
        have hPack := pack_cxxVecAtPtr_pod8 hElemLen hElemFrom (block := block)
          (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap) (xs := srcXs)
          hVec hCap0 hFits hBufNe hBuf63
        refine Entails.trans (by
          sep_frame : _ ⊢
            (ptsToU64 vecPtr .full bufPtr ∗
              ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) ∗
              ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
              ptsTo bufPtr .full (srcXs.flatMap elemBytes) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) (8 * (cap - srcXs.length)) ∗
              block bufPtr (8 * cap)) ∗
            ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocPre) ?_
        refine sepConj_mono ?_ (sepConj_mono_right _ (hNoGrow hFits))
        exact Entails.trans hPack
          (sepExists_intro (fun b => CxxVecAtPtr block 8 elemRep vecPtr cap b srcXs) bufPtr)
      · -- Sub-path B2: `xs.length < srcXs.length ≤ cap` -> B9 (memmove) -> B10 -> B11 (loop) -> B12 -> B14 -> B15 -> ret
        prog_branch_false by rw [hLenDiff, hLenAshr, hUleLen]; simp [hLeLen]
        prog_steps_block
        -- Split `srcXs` at `xs.length`
        have hSrcSplit : ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) =
            (ptsTo firstPtr dqSrc ((srcXs.take xs.length).flatMap elemBytes) ∗
              ptsTo (firstPtr + BitVec.ofNat 64 (8 * xs.length)) dqSrc
                ((srcXs.drop xs.length).flatMap elemBytes)) := by
          have h1 : srcXs.flatMap elemBytes =
              (srcXs.take xs.length).flatMap elemBytes ++
              (srcXs.drop xs.length).flatMap elemBytes := by
            rw [← List.flatMap_append, List.take_append_drop]
          rw [h1, ptsTo_append (by
            rw [flatMap_length_pod8 hElemLen, flatMap_length_pod8 hElemLen,
              List.length_take, List.length_drop]; omega)]
          rw [flatMap_length_pod8 hElemLen, List.length_take, Nat.min_eq_left (by omega)]
        conv => lhs; rw [hSrcSplit]
        -- B9: memmove(bufPtr, firstPtr, 8 * xs.length)
        prog_ext_call! (vecPod8AssignExt_has_memmove pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length dqSrc
            (xs.flatMap elemBytes) ((srcXs.take xs.length).flatMap elemBytes)) => _mm2
        · rw [hLenDiff, flatMap_length_pod8 hElemLen, flatMap_length_pod8 hElemLen,
            List.length_take, Nat.min_eq_left (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * xs.length < 2 ^ 64)]
          exact ⟨rfl, rfl, by omega, by omega⟩
        -- B9 remainder: load endPtr; compare midPtr == lastPtr -> false -> B10
        prog_steps_block
        have hMidNeLast : (firstPtr + BitVec.ofNat 64 (8 * xs.length) ==
            firstPtr + BitVec.ofNat 64 (8 * srcXs.length)) = false := by
          apply beq_false_of_ne; intro h
          have := (bv64_add_eq_iff (p := firstPtr) (by omega) (by omega)).mp h
          omega
        prog_branch_false by rw [hLenDiff]; exact hMidNeLast
        -- B10 -> B11 (word-copy loop)
        prog_steps_block
        -- Split uninit spare `[bufPtr + 8*len .. bufPtr + 8*cap)` into `[8*(n - len), 8*(cap - n)]`
        have hUninitSplit :
            ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length)) =
            (ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (srcXs.drop xs.length).length) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) (8 * (cap - srcXs.length))) := by
          rw [List.length_drop,
            show 8 * (cap - xs.length) = 8 * (srcXs.length - xs.length) + 8 * (cap - srcXs.length) by omega,
            ptsToUninit_add (by omega), bv64_add_nat_add,
            show 8 * xs.length + 8 * (srcXs.length - xs.length) = 8 * srcXs.length by omega]
        rw [hUninitSplit, hLenDiff]
        have hMidLast : firstPtr + BitVec.ofNat 64 (8 * xs.length) +
            BitVec.ofNat 64 (8 * (srcXs.drop xs.length).length) =
            firstPtr + BitVec.ofNat 64 (8 * srcXs.length) := by
          rw [List.length_drop, bv64_add_nat_add]; congr 1
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [← hMidLast]
        refine Entails.trans (by sep_perm)
          (vecPod8Assign_b11_loop hElemLen (dq := dqSrc) (xs := srcXs.drop xs.length)
            (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) ?_)
        -- B12 -> B14 -> B15 -> ret
        have hDstEnd : bufPtr + BitVec.ofNat 64 (8 * xs.length) +
            BitVec.ofNat 64 (8 * (srcXs.drop xs.length).length) =
            bufPtr + BitVec.ofNat 64 (8 * srcXs.length) := by
          rw [List.length_drop, bv64_add_nat_add]; congr 1
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [hDstEnd]
        prog_steps_block
        prog_steps_block
        prog_steps_block
        simp only [matchGprList]
        have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
          fun _ _ => rfl
        simp only [hEnc64]
        have hCapEq : vecPod8AssignCap cap srcXs.length = cap := by
          unfold vecPod8AssignCap; simp [hFits]
        rw [hCapEq]
        have hDstMerge :
            (ptsTo bufPtr .full ((srcXs.take xs.length).flatMap elemBytes) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (8 * xs.length)) .full
                ((srcXs.drop xs.length).flatMap elemBytes)) =
              ptsTo bufPtr .full (srcXs.flatMap elemBytes) := by
          have h1 : srcXs.flatMap elemBytes =
              (srcXs.take xs.length).flatMap elemBytes ++
              (srcXs.drop xs.length).flatMap elemBytes := by
            rw [← List.flatMap_append, List.take_append_drop]
          rw [h1, ptsTo_append (by
            rw [flatMap_length_pod8 hElemLen, flatMap_length_pod8 hElemLen,
              List.length_take, List.length_drop]; omega),
            flatMap_length_pod8 hElemLen, List.length_take, Nat.min_eq_left (by omega)]
        have hPack := pack_cxxVecAtPtr_pod8 hElemLen hElemFrom (block := block)
          (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap) (xs := srcXs)
          hVec hCap0 hFits hBufNe hBuf63
        refine Entails.trans (by
          rw [← hDstMerge, hSrcSplit]
          sep_frame : _ ⊢
            (ptsToU64 vecPtr .full bufPtr ∗
              ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) ∗
              ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
              ptsTo bufPtr .full (srcXs.flatMap elemBytes) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * srcXs.length)) (8 * (cap - srcXs.length)) ∗
              block bufPtr (8 * cap)) ∗
            ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocPre) ?_
        refine sepConj_mono ?_ (sepConj_mono_right _ (hNoGrow hFits))
        exact Entails.trans hPack
          (sepExists_intro (fun b => CxxVecAtPtr block 8 elemRep vecPtr cap b srcXs) bufPtr)
    · -- Path A: REALLOCATE (`cap < srcXs.length`, `cap ≠ 0`) -> B1 -> B2 (`_ZdlPvm`) -> B3..B7 -> B15 -> ret
      have hGrow : cap < srcXs.length := by omega
      prog_branch_false by rw [hCapDiff, hCapAshr, hUleCap]; simp [hFits]
      -- B1: bufPtr == 0 -> false -> B2
      prog_steps_block
      prog_branch_false by exact beq_false_of_ne hBufNe
      -- B2: store vec.__end_ = bufPtr; call _ZdlPvm(bufPtr, 8 * cap)
      prog_steps_block
      have hOldReclaim :
          (ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length))) ⊢
            |==> ptsToUninit bufPtr (8 * cap) := by
        have hOldLen : (xs.flatMap elemBytes).length = 8 * xs.length :=
          flatMap_length_pod8 hElemLen xs
        rw [← hOldLen, show 8 * (cap - xs.length) = 8 * cap - (xs.flatMap elemBytes).length by
          rw [hOldLen]; omega]
        exact AtomSep.IPM.ptsTo_reclaim_vec_prefix (cap := 8 * cap) (by rw [hOldLen]; omega) (by omega)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (cap - xs.length))) ∗
            block bufPtr (8 * cap) ∗ allocPre) ∗ _) ?_
      refine wpProgOps_call_ext_bupd rfl
        (vecPod8AssignExt_has_del pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length hGrow hCap0)
        (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hOldReclaim))
          (Entails.trans (sepConj_mono_left _ (bupd_frame_r _ _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_left _ (by
              simp only [v4Pod8DeleteSpec, mkV4GprSpec, envGetList, List.map, envGet,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                hCapDiff]
              exact pure_sepConj_intro_left ⟨rfl, rfl, hBufNe⟩ Entails.rfl)))))) ?_
      intro rets
      simp only [v4Pod8DeleteSpec, mkV4GprSpec]
      rcases rets with _ | ⟨_, _⟩
      rotate_left
      · simp only [matchGprList]; exact pure_sepConj_elim_left False.elim
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, matchGprList, List.reverse_nil, List.nil_append]
      -- Combine `[vecPtr, vecPtr+8)` for the 128-bit zero store `stp xzr, xzr, [vecPtr]`
      have hPairBuf :
          (ptsToU64 vecPtr .full bufPtr ∗
            ptsTo (vecPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 bufPtr))) =
            ptsTo vecPtr .full (leBytes64 bufPtr ++ leBytes64 bufPtr) :=
        ptsToU64_pair_eq_w128 vecPtr bufPtr bufPtr
      change (allocMid ∗ _) ⊢ _
      refine Entails.trans (by
        rw [← hPairBuf]
        sep_perm : _ ⊢ ptsTo vecPtr .full (leBytes64 bufPtr ++ leBytes64 bufPtr) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (8 * cap)) ∗
          ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗ allocMid) ?_
      -- B2 remainder: store 128-bit 0 at vecPtr, store 64-bit 0 at vecPtr + 16; br B3
      prog_steps_block
      have hPairZero :
          ptsTo vecPtr .full (Val.encodeLE MemW.w128 (Val.v128 0#128)) =
            (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 0#64) := by
        rw [encodeLE_w128_zero, ← ptsToU64_pair_eq_w128]
      have hEnc64 : ∀ a v, ptsTo a .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a .full v :=
        fun _ _ => rfl
      rw [hPairZero, hEnc64]
      refine Entails.trans (by sep_perm)
        (vecPod8Assign_grow_b3_wp hElemLen hElemFrom hVec hFirstB hSrcLt hGrow)

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for LLVM 22 `libc++` 8-byte POD
    `std::__1::vector<T>::__assign_with_size` over any matching `CodeAtom`, requiring only live
    veneers (`VecPod8AssignLiveVeneersLoaded`, excluding the dead throw site at `+0x140`). -/
theorem libcxx_vecPod8_assign_with_size_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hNoGrow : srcXs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < srcXs.length → cap = 0 → allocPre ⊢ allocMid)
    (hDel : cap < srcXs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack))
    (hNew : cap < srcXs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod8AssignNewSpec allocMid allocPost block (8 * srcXs.length) newStack))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack)) := by
  let entry := pl.atomAddr real.id
  let ext := vecPod8AssignExt pl entry block allocPre allocMid allocPost bufPtr cap srcXs.length
  let stackOf := vecPod8AssignStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    vecPod8AssignExt_sound hDel hNew hMemcpy hMemmove
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 0) (sn := 64 + Nat.max newStack deleteStack)
    (fn := vecPod8AssignWithSize_l2)
    (spec := vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
      bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack))
    hExt vecPod8Assign_lk0 rfl (Nat.le_refl _)
    (vecPod8Assign_lower_liveVeneers hMatch hCode hVen rfl rfl
      ⟨Nat.le_max_right _ _, Nat.le_max_left _ _, Nat.zero_le _, Nat.zero_le _⟩ rfl)
    (vecPod8AssignWithSize_callSpec_wp hElemLen hElemTo hElemFrom hNoGrow hZeroCap)

/-- Placement-generic `AbiCallOk` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` using live veneers. -/
theorem libcxx_vecPod8_assign_with_size_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hNoGrow : srcXs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < srcXs.length → cap = 0 → allocPre ⊢ allocMid)
    (hDel : cap < srcXs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack))
    (hNew : cap < srcXs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod8AssignNewSpec allocMid allocPost block (8 * srcXs.length) newStack))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignWithSizeSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_liveVeneers_fnSpecAt elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch block allocPre allocMid allocPost
      bufPtr cap xs dqSrc srcXs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hDel hNew hMemcpy hMemmove)

/-- Placement-generic `FnSpecAt` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : srcXs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < srcXs.length → cap = 0 → allocPre ⊢ allocMid)
    (hDel : cap < srcXs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack))
    (hNew : cap < srcXs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod8AssignNewSpec allocMid allocPost block (8 * srcXs.length) newStack))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignWithSizeCallSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod8_assign_with_size_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom hMatch block allocPre allocMid allocPost
    bufPtr cap xs dqSrc srcXs newStack deleteStack hCode
    (Entails.trans hVen vecPod8AssignLiveVeneersLoaded_of_atomVeneersLoaded)
    hNoGrow hZeroCap hDel hNew hMemcpy hMemmove

/-- Placement-generic `AbiCallOk` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : srcXs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < srcXs.length → cap = 0 → allocPre ⊢ allocMid)
    (hDel : cap < srcXs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod8AssignDeleteSpec allocPre allocMid block bufPtr (8 * cap) deleteStack))
    (hNew : cap < srcXs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod8AssignNewSpec allocMid allocPost block (8 * srcXs.length) newStack))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignWithSizeSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap xs dqSrc srcXs (64 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_fnSpecAt elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch block allocPre allocMid allocPost
      bufPtr cap xs dqSrc srcXs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hDel hNew hMemcpy hMemmove)

/-! ## 6. `CxxAbiIface` Specialization Wrappers (`CxxVecAtPtr` & `CxxVecAt`) -/

/-- Intermediate physical-memory budget after freeing the old buffer (when `cap ≠ 0`) and before
    allocating the new buffer on the reallocation path of `__assign_with_size`. -/
@[expose] def vecPod8AssignCxxAbiPhysMid (cap physAvail : Nat) : Nat :=
  if cap = 0 then physAvail else physAvail + Pure.freePhysRefund (8 * cap)

/-- Remaining physical-memory budget after 8-byte POD `std::__1::vector<T>::__assign_with_size`
    under `CxxAbiIface`. Unchanged when `n ≤ cap`; refunds `freePhysRefund (8 * cap)` (when
    `cap ≠ 0`) and then deducts `mallocPhysCost (8 * n)` when `cap < n`. -/
@[expose] def vecPod8AssignCxxAbiPhysOut (cap n physAvail : Nat) : Nat :=
  if n ≤ cap then physAvail
  else vecPod8AssignCxxAbiPhysMid cap physAvail - Pure.mallocPhysCost (8 * n)

/-- Remaining VA-slot budget after 8-byte POD `std::__1::vector<T>::__assign_with_size`
    under `CxxAbiIface`. Unchanged when `n ≤ cap`; deducts `mallocSlotsCost (8 * n)` when `cap < n`. -/
@[expose] def vecPod8AssignCxxAbiSlotsOut (cap n slotsAvail : Nat) : Nat :=
  if n ≤ cap then slotsAvail
  else slotsAvail - Pure.mallocSlotsCost (8 * n)

/-- Allocation budget precondition for 8-byte POD `std::__1::vector<T>::__assign_with_size`
    under `CxxAbiIface` (vacuously true when `n ≤ cap`). -/
@[expose] def VecPod8AssignCxxAbiFits (cap n physAvail slotsAvail : Nat) : Prop :=
  cap < n →
    8 * n ≤ Pure.MAX_MALLOC_REQ ∧
    Pure.mallocPhysCost (8 * n) ≤ vecPod8AssignCxxAbiPhysMid cap physAvail ∧
    Pure.mallocSlotsCost (8 * n) ≤ slotsAvail

/-- `CxxAbiIface`-specialized `CallSpec` exposing the exact post-assign capacity
    `vecPod8AssignCap cap srcXs.length` and buffer pointer `newBuf`. -/
@[expose] def vecPod8AssignWithSizeCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  vecPod8AssignWithSizeCallSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (vecPod8AssignCxxAbiPhysOut cap srcXs.length physAvail)
              (vecPod8AssignCxxAbiSlotsOut cap srcXs.length slotsAvail))
    bufPtr cap xs dqSrc srcXs
    (64 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)

/-- `CxxAbiIface`-specialized `AbiSpec` corresponding to `vecPod8AssignWithSizeCxxAbiCallSpec`. -/
@[expose] def vecPod8AssignWithSizeCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (vecPod8AssignWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
    physAvail slotsAvail).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` packing the post-assign vector directly into
    `CxxVecAt cxx.Block 8 elemRep vecPtr srcXs`. -/
@[expose] def vecPod8AssignWithSizeCxxAbiVecAtCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  .fn4_void (stackNeed := 64 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    (pre := fun vecPtr firstPtr lastPtr nBV =>
      ⌜lastPtr = firstPtr + BitVec.ofNat 64 (8 * srcXs.length) ∧
        nBV = BitVec.ofNat 64 srcXs.length ∧
        firstPtr.toNat + 8 * srcXs.length ≤ 2 ^ 64 ∧
        srcXs.length < 2 ^ 60⌝ ∗
      CxxVecAtPtr cxx.Block 8 elemRep vecPtr cap bufPtr xs ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
      cxx.Heap physAvail slotsAvail)
    (post := fun vecPtr firstPtr _ _ =>
      CxxVecAt cxx.Block 8 elemRep vecPtr srcXs ∗
      ptsTo firstPtr dqSrc (srcXs.flatMap elemBytes) ∗
      cxx.Heap (vecPod8AssignCxxAbiPhysOut cap srcXs.length physAvail)
               (vecPod8AssignCxxAbiSlotsOut cap srcXs.length slotsAvail))

end -- public section

private theorem userVaLimit_lt_2_63 : USER_VA_LIMIT < 2 ^ 63 := by
  decide

private theorem maxMallocReq_lt_2_64 : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  decide

private theorem cxxAbi_vecPod8NewSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {cap n physAvail slotsAvail : Nat}
    (hGrow : cap < n)
    (hFits : VecPod8AssignCxxAbiFits cap n physAvail slotsAvail) :
    let physMid := vecPod8AssignCxxAbiPhysMid cap physAvail
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8AssignNewSpec (cxx.Heap physMid slotsAvail)
        (cxx.Heap (vecPod8AssignCxxAbiPhysOut cap n physAvail)
                  (vecPod8AssignCxxAbiSlotsOut cap n slotsAvail))
        cxx.Block (8 * n) cxx.newStackNeed) := by
  dsimp only
  have ⟨hReqMax, hPhys, hSlots⟩ := hFits hGrow
  have hNew64 : 8 * n < 2 ^ 64 := Nat.lt_of_le_of_lt hReqMax maxMallocReq_lt_2_64
  have hOutPhys : vecPod8AssignCxxAbiPhysOut cap n physAvail =
      vecPod8AssignCxxAbiPhysMid cap physAvail - Pure.mallocPhysCost (8 * n) := by
    unfold vecPod8AssignCxxAbiPhysOut; simp [show ¬(n ≤ cap) by omega]
  have hOutSlots : vecPod8AssignCxxAbiSlotsOut cap n slotsAvail =
      slotsAvail - Pure.mallocSlotsCost (8 * n) := by
    unfold vecPod8AssignCxxAbiSlotsOut; simp [show ¬(n ≤ cap) by omega]
  rw [hOutPhys, hOutSlots]
  refine AbiCallOk.def_iff.mpr fun rb stkCap hSp hLe => ?_
  refine Reaches.mono_pre (by
    simp only [vecPod8AssignNewSpec]
    sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 (8 * n)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗
        cxx.Heap (vecPod8AssignCxxAbiPhysMid cap physAvail) slotsAvail)) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hToNat : rb.x0.toNat = 8 * n := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNew64]
  have hMaxEq : max rb.x0.toNat 1 = 8 * n := by rw [hToNat]; omega
  refine Reaches.conseq ?_ (fun _ => ?_)
    (AbiCallOk.def_iff.mp (cxx.new_ok_in_ctx hCxx (vecPod8AssignCxxAbiPhysMid cap physAvail) slotsAvail)
      rb stkCap hSp hLe)
  · simp only [cxxNewNonOomSpec, hMaxEq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hReqMax, hPhys, hSlots⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    simp only [cxxNewNonOomSpec, vecPod8AssignNewSpec, hMaxEq]
    refine pure_sepConj_elim_left fun ⟨hNe, _, hVa, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hNe, Nat.lt_of_le_of_lt hVa userVaLimit_lt_2_63⟩ Entails.rfl

private theorem cxxAbi_vecPod8DeleteSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (bufPtr : BitVec 64) (cap physAvail slotsAvail : Nat) (hCapNe : cap ≠ 0) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8AssignDeleteSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (vecPod8AssignCxxAbiPhysMid cap physAvail) slotsAvail)
        cxx.Block bufPtr (8 * cap) cxx.deleteStackNeed) := by
  have hMidEq : vecPod8AssignCxxAbiPhysMid cap physAvail =
      physAvail + Pure.freePhysRefund (8 * cap) := by
    unfold vecPod8AssignCxxAbiPhysMid; simp [hCapNe]
  rw [hMidEq]
  have hBlk := CxxAbiIface.freeBlock_of_budget (ptr := bufPtr) (req := 8 * cap)
    (AbiCallOk.mono_ctx hCxx (cxx.delete_sized_ok (Pure.freePhysRefund (8 * cap)) physAvail slotsAvail))
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block bufPtr (8 * cap) physAvail slotsAvail cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hBlk
  intro rb
  simp only [vecPod8AssignDeleteSpec, freeBlockBudgetSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl

private theorem vecPod8AssignCxxAbi_noGrow {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {cap n physAvail slotsAvail : Nat} (hLe : n ≤ cap) :
    cxx.Heap physAvail slotsAvail ⊢
      cxx.Heap (vecPod8AssignCxxAbiPhysOut cap n physAvail)
               (vecPod8AssignCxxAbiSlotsOut cap n slotsAvail) := by
  simp only [vecPod8AssignCxxAbiPhysOut, vecPod8AssignCxxAbiSlotsOut, hLe, ↓reduceIte]
  exact Entails.rfl

private theorem vecPod8AssignCxxAbi_zeroCap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {cap physAvail slotsAvail : Nat} (hCap0 : cap = 0) :
    cxx.Heap physAvail slotsAvail ⊢
      cxx.Heap (vecPod8AssignCxxAbiPhysMid cap physAvail) slotsAvail := by
  subst hCap0
  simp only [vecPod8AssignCxxAbiPhysMid, ↓reduceIte]
  exact Entails.rfl

private theorem vecPod8AssignWithSize_pack_vecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    {bufPtr : BitVec 64} {cap : Nat} {xs : List α}
    {dqSrc : Dfrac} {srcXs : List α} {physAvail slotsAvail : Nat}
    (h : ctx ⊢ FnSpecAt onExit entry
      (vecPod8AssignWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail)) :
    ctx ⊢ FnSpecAt onExit entry
      (vecPod8AssignWithSizeCxxAbiVecAtCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) := by
  refine Entails.trans h (fnSpecAt_mono (fun _ => Entails.rfl) (fun args _ => ?_)
    (Nat.le_refl _) rfl rfl rfl)
  dsimp only [vecPod8AssignWithSizeCxxAbiCallSpec, vecPod8AssignWithSizeCallSpec,
    vecPod8AssignWithSizeCxxAbiVecAtCallSpec, CallSpec.fn4_void]
  refine sepConj_mono_left _ ?_
  refine sepExists_elim fun newBuf => ?_
  exact Entails.trans
    (sepExists_intro (fun b => CxxVecAtPtr cxx.Block 8 elemRep _ _ b _) newBuf)
    (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr cxx.Block 8 elemRep _ c b _)
      (vecPod8AssignCap cap srcXs.length))

public section

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` using live veneers. -/
theorem libcxx_vecPod8_assign_with_size_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod8AssignCxxAbiFits cap srcXs.length physAvail slotsAvail)
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) :=
  libcxx_vecPod8_assign_with_size_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom hMatch cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (vecPod8AssignCxxAbiPhysMid cap physAvail) slotsAvail)
    (cxx.Heap (vecPod8AssignCxxAbiPhysOut cap srcXs.length physAvail)
              (vecPod8AssignCxxAbiSlotsOut cap srcXs.length slotsAvail))
    bufPtr cap xs dqSrc srcXs cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen
    (fun hLe => vecPod8AssignCxxAbi_noGrow cxx hLe)
    (fun _ hCap0 => vecPod8AssignCxxAbi_zeroCap cxx hCap0)
    (fun _ hCapNe => cxxAbi_vecPod8DeleteSpec cxx hCxx bufPtr cap physAvail slotsAvail hCapNe)
    (fun hGrow => cxxAbi_vecPod8NewSpec cxx hCxx hGrow hFits)
    hMemcpy hMemmove

/-- `CxxAbiIface`-specialized `AbiCallOk` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` using live veneers. -/
theorem libcxx_vecPod8_assign_with_size_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod8AssignCxxAbiFits cap srcXs.length physAvail slotsAvail)
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignWithSizeCxxAbiSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch bufPtr cap xs dqSrc srcXs physAvail slotsAvail
      hCode hVen hCxx hFits hMemcpy hMemmove)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod8AssignCxxAbiFits cap srcXs.length physAvail slotsAvail)
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) :=
  libcxx_vecPod8_assign_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes
    hElemLen hElemTo hElemFrom hMatch bufPtr cap xs dqSrc srcXs physAvail slotsAvail hCode
    (Entails.trans hVen vecPod8AssignLiveVeneersLoaded_of_atomVeneersLoaded)
    hCxx hFits hMemcpy hMemmove

/-- `CxxAbiIface`-specialized `AbiCallOk` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecPod8_assign_with_size_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod8AssignCxxAbiFits cap srcXs.length physAvail slotsAvail)
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8AssignWithSizeCxxAbiSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecPod8_assign_with_size_cxxAbi_fnSpecAt cxx elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch bufPtr cap xs dqSrc srcXs physAvail slotsAvail
      hCode hVen hCxx hFits hMemcpy hMemmove)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for 8-byte POD
    `std::__1::vector<T>::__assign_with_size`, packing the result into `CxxVecAt`. -/
theorem libcxx_vecPod8_assign_with_size_cxxAbi_vecAt_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α)
    (dqSrc : Dfrac) (srcXs : List α)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod8AssignLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod8AssignCxxAbiFits cap srcXs.length physAvail slotsAvail)
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8AssignWithSizeCxxAbiVecAtCallSpec cxx elemRep elemBytes bufPtr cap xs dqSrc srcXs
        physAvail slotsAvail) :=
  vecPod8AssignWithSize_pack_vecAt cxx
    (libcxx_vecPod8_assign_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch bufPtr cap xs dqSrc srcXs physAvail slotsAvail
      hCode hVen hCxx hFits hMemcpy hMemmove)

end -- public section

end VerifiedLibraries.Libcxx.Vector
