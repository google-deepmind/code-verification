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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecU8Grow
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.VecU8InsertWithSizeDecomp
import VerifiedLibraries.Libcxx.Generated.VecU8InsertWithSizeEhDecomp

/-!
# LLVM 22 `libc++` `std::__1::vector<uint8_t>::__insert_with_size` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecU8Insert`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt` and `AbiCallOk`)
for both canonical LLVM 22 `libc++` `std::__1::vector<uint8_t>::__insert_with_size` variants
(`512` B, `128` insns, `112`-byte stack frame, `9` `.call26` relocations — `8` live plus `1` dead
`__throw_length_error` tail call at `+0x1fc`):
1. `-fno-exceptions`: any `CodeAtom` matching `vecU8InsertWithSizeCanonAtom`
   (`isVecU8InsertWithSizeAtom real throwLenSym = true`).
2. `-fexceptions`: any `CodeAtom` matching `vecU8InsertWithSizeEhCanonAtom`
   (`isVecU8InsertWithSizeEhAtom real throwLenSym = true`).

Covers all control-flow paths:
- Empty insert (`srcBs.length = 0`): no-op returning `posPtr = bufPtr + posIdx`.
- Reallocating growth (`cap < bs.length + srcBs.length`): allocates
  `newCap = vecU8RecommendCap bs.length cap srcBs.length` via `_Znwm`, copies inserted bytes, suffix,
  and prefix via `memcpy`, frees the old buffer via `_ZdlPvm` when `cap ≠ 0`, updates
  `{__begin_, __end_, __cap_}`, and returns `newBuf + posIdx`.
- In-place insert (`bs.length + srcBs.length ≤ cap`): handles both `srcBs.length ≤ bs.length - posIdx`
  (byte-copy tail extension + overlapping `memmove` + `memmove`) and `bs.length - posIdx < srcBs.length`
  (byte-copy overflow tail, append fast-path when `posIdx = bs.length`, or byte-copy suffix shift +
  `memmove`), updating `__end_` and returning `bufPtr + posIdx`.

The core contract (`vecU8InsertWithSizeCallSpec` / `vecU8InsertWithSizeSpec`) is parametric in
`(block, allocPre, allocMid, allocPost)` and accepts any `_Znwm`, `memmove`, `memcpy`, and `_ZdlPvm`
contracts, with `CxxAbiIface` specialization wrappers over `CxxVecAtPtr` and `CxxVecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.VecU8InsertWithSizeDecomp
open VerifiedLibraries.Libcxx.Generated.VecU8InsertWithSizeEhDecomp

/-! ## 1. Public Specifications & Live-Veneer Predicate -/

public section

/-- `CxxElemsAt 1 vecU8ElemRep` is identical to contiguous `ptsTo` byte ownership. -/
theorem cxxElemsAt_vecU8_eq_ptsTo (p : BitVec 64) (bs : List (BitVec 8))
    (h264 : bs.length ≤ 2 ^ 64) :
    CxxElemsAt 1 vecU8ElemRep p bs = ptsTo p .full bs :=
  cxxElemsAt_vecU8ElemRep_eq_ptsTo p bs h264

/-- Reallocated capacity computed by LLVM 22 `libc++`
    `std::__1::vector<uint8_t>::__recommend(len + n)`:
    `max (len + n) (2 * cap)` when `cap < 2 ^ 62 - 1`, else `2 ^ 63 - 1`. -/
@[expose] def vecU8RecommendCap (len cap n : Nat) : Nat :=
  if cap < 2 ^ 62 - 1 then Nat.max (len + n) (2 * cap) else 2 ^ 63 - 1

/-- Post-insert capacity for `std::__1::vector<uint8_t>::__insert_with_size`. -/
@[expose] def vecU8InsertCap (len cap n : Nat) : Nat :=
  if len + n ≤ cap then cap else vecU8RecommendCap len cap n

/-- Minimal exact-size `operator new(size_t)` (`_Znwm`) `AbiSpec` sufficient for
    `std::__1::vector<uint8_t>::__insert_with_size` reallocation. -/
@[expose] def vecU8NewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (sz newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗ allocPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + sz < 2 ^ 63⌝ ∗
    ptsToUninit rb'.x0 sz ∗
    block rb'.x0 sz ∗
    allocMid

/-- Minimal exact-block sized `operator delete(void*, size_t)` (`_ZdlPvm`) `AbiSpec`
    sufficient for `std::__1::vector<uint8_t>::__insert_with_size` reallocation. -/
@[expose] def vecU8DeleteSizedSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sz deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr sz ∗
    block ptr sz ∗
    allocMid
  post := fun _ _ => allocPost

/-- Allocator-parametric ProofLib V2 `CallSpec` for LLVM 22 `libc++`
    `std::__1::vector<uint8_t>::__insert_with_size`:
    `x0 = vecPtr`, `x1 = bufPtr + posIdx`, `x2 = firstPtr`, `x3 = firstPtr + srcBs.length`,
    `x4 = srcBs.length`; returns `newBuf + posIdx` in `x0`. -/
@[expose] def vecU8InsertWithSizeCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  .fn5 (stackNeed := stackNeed)
    (pre := fun vecPtr posPtr firstPtr lastPtr nBV =>
      ⌜posIdx ≤ bs.length ∧
        posPtr = bufPtr + BitVec.ofNat 64 posIdx ∧
        lastPtr = firstPtr + BitVec.ofNat 64 srcBs.length ∧
        nBV = BitVec.ofNat 64 srcBs.length ∧
        firstPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
        bs.length + srcBs.length < 2 ^ 63⌝ ∗
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
      ptsTo firstPtr dqSrc srcBs ∗
      allocPre)
    (post := fun vecPtr _ firstPtr _ _ ret =>
      ∃ₛ newBuf : BitVec 64,
        ⌜ret = newBuf + BitVec.ofNat 64 posIdx⌝ ∗
        CxxVecAtPtr block 1 vecU8ElemRep vecPtr
          (vecU8InsertCap bs.length cap srcBs.length) newBuf
          (bs.take posIdx ++ srcBs ++ bs.drop posIdx) ∗
        ptsTo firstPtr dqSrc srcBs ∗
        allocPost)

/-- Allocator-parametric `AbiSpec` corresponding to `vecU8InsertWithSizeCallSpec`. -/
@[expose] def vecU8InsertWithSizeSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (stackNeed : Nat) : AbiSpec :=
  (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
    stackNeed).toAbiSpec

/-- The `8` live `.call26` relocation offsets in `vecU8InsertWithSize{,Eh}CanonAtom`
    (omitting the dead `__throw_length_error` call at `0x1fc`). -/
@[expose] def vecU8InsertLiveRelocOffsets : List Nat :=
  [0x84, 0xfc, 0x124, 0x140, 0x15c, 0x174, 0x1c4, 0x1d4]

/-- Persistent predicate asserting that every live `.call26` relocation in
    `std::__1::vector<uint8_t>::__insert_with_size` (`vecU8InsertLiveRelocOffsets`, excluding the
    dead throw site at `0x1fc`) has a valid loaded veneer whenever `pl.veneerAt` is `some`. -/
@[expose] def VecU8InsertLiveVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ vecU8InsertLiveRelocOffsets ∧ pl.veneerAt atom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecU8InsertLiveVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecU8InsertLiveVeneersLoaded atom pl) := by
  unfold VecU8InsertLiveVeneersLoaded
  infer_instance

/-- Any full `AtomVeneersLoaded atom pl` entails `VecU8InsertLiveVeneersLoaded atom pl`. -/
theorem vecU8InsertLiveVeneersLoaded_of_atomVeneersLoaded {atom : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded atom pl ⊢ VecU8InsertLiveVeneersLoaded atom pl := by
  have hget := @AtomVeneersLoaded.get atom pl
  unfold VecU8InsertLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- When no live `.call26` relocation in `vecU8InsertLiveRelocOffsets` uses a veneer,
    `VecU8InsertLiveVeneersLoaded atom pl` holds from `emp`. -/
theorem vecU8InsertLiveVeneersLoaded_of_noVeneers {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off ∈ vecU8InsertLiveRelocOffsets, pl.veneerAt atom.id off = none) :
    emp ⊢ VecU8InsertLiveVeneersLoaded atom pl := by
  unfold VecU8InsertLiveVeneersLoaded
  ipm enter
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hoff, hven⟩
  rw [hno r.offset hoff] at hven
  cases hven

end -- public section

/-! ## 2. Private IR Equivalence, Live-Veneer Transport, & V5 Environment -/

private theorem vecU8InsertWithSize_l1_blocks_tail_eq :
    vecU8InsertWithSize_l1.blocks.tail = vecU8InsertWithSizeEh_l1.blocks.tail := rfl

private theorem vecU8InsertWithSize_l1_block0_raise_eq :
    L2.raiseBlock .erased {} (vecU8InsertWithSize_l1.blocks.head!) =
    L2.raiseBlock .erased {} (vecU8InsertWithSizeEh_l1.blocks.head!) := by
  decide

private theorem vecU8InsertWithSize_l2_eq_eh :
    vecU8InsertWithSize_l2 = vecU8InsertWithSizeEh_l2 := by
  have h1 : vecU8InsertWithSize_l2 = L2.raiseFn .erased vecU8InsertWithSize_l1 {} := rfl
  have h2 : vecU8InsertWithSizeEh_l2 = L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {} := rfl
  rw [h1, h2]
  have hb1 : (L2.raiseFn .erased vecU8InsertWithSize_l1 {}).blocks =
      vecU8InsertWithSize_l1.blocks.map (L2.raiseBlock .erased {}) :=
    L2.raiseFn_blocks_eq_map .erased vecU8InsertWithSize_l1 {} (Or.inl rfl)
  have hb2 : (L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}).blocks =
      vecU8InsertWithSizeEh_l1.blocks.map (L2.raiseBlock .erased {}) :=
    L2.raiseFn_blocks_eq_map .erased vecU8InsertWithSizeEh_l1 {} (Or.inl rfl)
  have hMeta1 := L2.raiseFn_meta .erased vecU8InsertWithSize_l1 {}
  have hMeta2 := L2.raiseFn_meta .erased vecU8InsertWithSizeEh_l1 {}
  have hCc : (L2.raiseFn .erased vecU8InsertWithSize_l1 {}).cc =
      (L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}).cc := by
    rw [hMeta1.1, hMeta2.1]; rfl
  have hEntry : (L2.raiseFn .erased vecU8InsertWithSize_l1 {}).entry =
      (L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}).entry := by
    rw [hMeta1.2.1, hMeta2.2.1]; rfl
  have hAlloc : (L2.raiseFn .erased vecU8InsertWithSize_l1 {}).allocas =
      (L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}).allocas := by
    rw [hMeta1.2.2, hMeta2.2.2]; rfl
  have hBlocks : (L2.raiseFn .erased vecU8InsertWithSize_l1 {}).blocks =
      (L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}).blocks := by
    rw [hb1, hb2]
    cases hl1 : vecU8InsertWithSize_l1.blocks with
    | nil =>
      have : vecU8InsertWithSize_l1.blocks.length = 25 := by decide
      simp [hl1] at this
    | cons a tl1 =>
      cases hl2 : vecU8InsertWithSizeEh_l1.blocks with
      | nil =>
        have : vecU8InsertWithSizeEh_l1.blocks.length = 25 := by decide
        simp [hl2] at this
      | cons b tl2 =>
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, ?_⟩
        · have hHead := vecU8InsertWithSize_l1_block0_raise_eq
          rw [hl1, hl2] at hHead
          exact hHead
        · have hTail := vecU8InsertWithSize_l1_blocks_tail_eq
          rw [hl1, hl2] at hTail
          exact congrArg (List.map (L2.raiseBlock .erased {})) hTail
  cases f1 : L2.raiseFn .erased vecU8InsertWithSize_l1 {}
  cases f2 : L2.raiseFn .erased vecU8InsertWithSizeEh_l1 {}
  simp only [f1, f2] at hCc hEntry hAlloc hBlocks
  subst hCc; subst hEntry; subst hAlloc; subst hBlocks; rfl

private theorem vecU8Insert_liveOffset_check :
    vecU8InsertWithSizeCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecU8InsertWithSize_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then vecU8InsertLiveRelocOffsets.contains r.offset
        else true
      else true) = true := by decide

private theorem vecU8InsertEh_liveOffset_check :
    vecU8InsertWithSizeEhCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecU8InsertWithSizeEh_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then vecU8InsertLiveRelocOffsets.contains r.offset
        else true
      else true) = true := by decide

private theorem VecU8InsertLiveVeneersLoaded.get {atom : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset ∈ vecU8InsertLiveRelocOffsets) (hven : pl.veneerAt atom.id r.offset = some v) :
    VecU8InsertLiveVeneersLoaded atom pl ⊢
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
  unfold VecU8InsertLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _ (pure_intro (φ := r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ vecU8InsertLiveRelocOffsets ∧ pl.veneerAt atom.id r.offset = some v)
      ⟨hmem, hkind, hoff, hven⟩)) ?_
  exact sepImp_elim Entails.rfl

private theorem liveVeneers_transport_of_match {real canon : CodeAtom}
    {hints : Arm64AtomHints} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap))
    (hchk : canon.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then vecU8InsertLiveRelocOffsets.contains r.offset
        else true
      else true) = true) :
    VecU8InsertLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded canon hints (pullPlacement0 pl idMap symMap) := by
  have hget := @VecU8InsertLiveVeneersLoaded.get real pl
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
  have hliveB : hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hbMem, hbNotDead, hlo, hhi⟩
    rw [List.any_eq_true]
    exact ⟨b, hbMem, by simp [hbNotDead, hlo, hhi]⟩
  have hoffB : vecU8InsertLiveRelocOffsets.contains r.offset = true := by
    rw [List.all_eq_true] at hchk
    have hr := hchk r hmem
    simpa [hkindB, hliveB] using hr
  have hoff : r.offset ∈ vecU8InsertLiveRelocOffsets := by
    simpa [List.contains_iff_mem] using hoffB
  have hoff' : (remapReloc0 idMap symMap r).offset ∈ vecU8InsertLiveRelocOffsets := by
    simpa [remapReloc0, remapReloc0For] using hoff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, hid, remapReloc0, remapReloc0For] using hven
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hoff' hven')
  ipm goal exact hV

private theorem vecU8InsertWithSize_l1_noTls : fnUsesTlsBase vecU8InsertWithSize_l1 = false := by
  decide

private theorem vecU8InsertWithSizeEh_l1_noTls : fnUsesTlsBase vecU8InsertWithSizeEh_l1 = false := by
  decide

private theorem vecU8InsertWithSize_cc_eq :
    vecU8InsertWithSize_cc = aapcs64CallConv 5 1 0 0 false := by decide

private theorem vecU8InsertWithSize_lk0 :
    vecU8InsertWithSize_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide

private theorem vecU8InsertWithSize_lk1 :
    vecU8InsertWithSize_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem vecU8InsertWithSize_lk2 :
    vecU8InsertWithSize_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem vecU8InsertWithSize_lk3 :
    vecU8InsertWithSize_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem vecU8InsertWithSize_frame_eq :
    vecU8InsertWithSize_hints.frameSize = 112 := by decide

private theorem vecU8InsertWithSizeEh_frame_eq :
    vecU8InsertWithSizeEh_hints.frameSize = 112 := by decide

private def vecInsertProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := vecU8InsertWithSize_l2, cc := 0 }

private def vecInsertSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_Znwm"
  | 1 => pl.symAddr "memmove"
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_ZdlPvm"
  | _ => entry

private def vecInsertStackOf (newStack deleteStack : Nat) : SymId → Nat
  | 0 => newStack
  | 1 => 0
  | 2 => 0
  | 3 => deleteStack
  | _ => 112 + Nat.max newStack deleteStack

private def v4NewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs => match xs with
      | [req] => ⌜req = BitVec.ofNat 64 sz⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + sz < 2 ^ 63⌝ ∗
        ptsToUninit ptr sz ∗
        block ptr sz ∗
        allocMid
      | _ => ⌜False⌝)

private def v4DeleteSizedSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun xs => match xs with
      | [p, s] =>
        ⌜p = ptr ∧ s = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr sz ∗
        block ptr sz ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def v4MemcpyUninitSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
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

private def v4MemmoveSpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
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

private def v4MemmoveInBufSpec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜dst = base + BitVec.ofNat 64 dstOff ∧
          src = base + BitVec.ofNat 64 srcOff ∧
          dstOff + n.toNat ≤ bufBs.length ∧
          srcOff + n.toNat ≤ bufBs.length ∧
          n.toNat < 2 ^ 63 ∧
          base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _, n], [ret] =>
        ptsTo base .full
          (AtomSep.Pure.writeSlice bufBs dstOff
            (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def vecInsertExt (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap len n : Nat) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (vecInsertSymAddr pl entry) vecU8InsertWithSize_ccTable
  let e1 := e0.withCallFam 0 1 (fun _ : PLift (cap < len + n) =>
    v4NewSpec allocPre allocMid block (vecU8RecommendCap len cap n))
  let e2 := e1.withCallFam 1 2 (fun p : Dfrac × List (BitVec 8) × List (BitVec 8) =>
    v4MemmoveSpec p.1 p.2.1 p.2.2)
  let e3 := e2.withCallFam 1 2 (fun p : BitVec 64 × List (BitVec 8) × Nat × Nat =>
    v4MemmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
  let e4 := e3.withCallFam 2 2 (fun p : Dfrac × List (BitVec 8) =>
    v4MemcpyUninitSpec p.1 p.2)
  e4.withCallFam 3 3 (fun _ : PLift (cap < len + n ∧ cap ≠ 0) =>
    v4DeleteSizedSpec allocMid allocPost block bufPtr cap)

private theorem vecInsertExt_symAddr (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap len n : Nat) :
    (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n).symAddr =
      vecInsertSymAddr pl entry := rfl

private theorem vecInsertExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n newStack deleteStack : Nat}
    (hnew : cap < len + n →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap len cap n) newStack))
    (hmemmove : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs srcBs))
    (hmemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdel : cap < len + n → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    Arm64ExtSound onExit ctx
      (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      (vecInsertStackOf newStack deleteStack) .sysv := by
  unfold vecInsertExt v4NewSpec v4MemmoveSpec v4MemmoveInBufSpec v4MemcpyUninitSpec v4DeleteSizedSpec
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 0)
    (abiSpec := fun _ : PLift (cap < len + n ∧ cap ≠ 0) =>
      vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)
    ?_ vecU8InsertWithSize_lk3 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨⟨hG, hC⟩⟩ => hdel hG hC)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    ?_ vecU8InsertWithSize_lk2 (fun _ => Nat.le_refl _)
    (fun p rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hLen, hD, hS⟩ => ?_
      refine pure_sepConj_intro_left ⟨hLen, hD, hS⟩ ?_
      rw [hLen]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hmemcpy p.1 p.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : BitVec 64 × List (BitVec 8) × Nat × Nat =>
      memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
    ?_ vecU8InsertWithSize_lk2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hmemmoveInBuf p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) × List (BitVec 8) =>
      memmoveSpec p.1 p.2.1 p.2.2)
    ?_ vecU8InsertWithSize_lk2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hmemmove p.1 p.2.1 p.2.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1)
    (abiSpec := fun _ : PLift (cap < len + n) =>
      vecU8NewSpec allocPre allocMid block (vecU8RecommendCap len cap n) newStack)
    (arm64ExtSound_empty _ _ _) vecU8InsertWithSize_lk1 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨hG⟩ => hnew hG)

/-! ## 3. Private Arithmetic, List, SL Helpers, & Byte-Copy Loops (`B8`, `B11`, `B20`) -/

private theorem bv64_add_nat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_sub_add_cancel (p : BitVec 64) (a : Nat) :
    p + BitVec.ofNat 64 a - p = BitVec.ofNat 64 a := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_add_sub_add (p : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (p + BitVec.ofNat 64 a) - (p + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have h1 : p + BitVec.ofNat 64 a = (p + BitVec.ofNat 64 b) + BitVec.ofNat 64 (a - b) := by
    rw [bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [h1, BitVec.add_comm (p + BitVec.ofNat 64 b), BitVec.add_sub_cancel]

private theorem bv64_add_sub_nat (p : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (p + BitVec.ofNat 64 a) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  have h1 : p + BitVec.ofNat 64 a = (p + BitVec.ofNat 64 (a - b)) + BitVec.ofNat 64 b := by
    rw [bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [h1, BitVec.add_sub_cancel]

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

private theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    have : 2 * a < 2 ^ 64 := by omega
    simp [this]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    have : 2 * b < 2 ^ 64 := by omega
    simp [this]
  rw [h1, h2]; by_cases h : a < b <;> simp [h]

private theorem bv64_sle_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.sle (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    have : 2 * a < 2 ^ 64 := by omega
    simp [this]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    have : 2 * b < 2 ^ 64 := by omega
    simp [this]
  rw [h1, h2]; by_cases h : a ≤ b <;> simp [h]

private theorem ptsTo_eq_cons {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {rest : List (BitVec 8)}
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  have h : b :: rest = [b] ++ rest := rfl
  rw [h, ptsTo_append (by simp; omega)]; rfl

private theorem ptsToUninit_eq_cons {p : BitVec 64} {k : Nat} (hk : k + 1 ≤ 2 ^ 64) :
    ptsToUninit p (k + 1) = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) k) := by
  rw [show k + 1 = 1 + k by omega, ptsToUninit_add (by omega)]

private theorem ptsTo_snoc_u8 {p : BitVec 64} {dq : Dfrac} {done : List (BitVec 8)} {b : BitVec 8}
    (hlen : done.length + 1 ≤ 2 ^ 64) :
    (ptsTo p dq done ∗ ptsToU8 (p + BitVec.ofNat 64 done.length) dq b) =
      ptsTo p dq (done ++ [b]) := by
  rw [ptsTo_append (by simp; omega)]; rfl

private theorem ptsTo_snoc_byte {p : BitVec 64} {dq : Dfrac} {done : List (BitVec 8)} {b : BitVec 8}
    (hlen : done.length + 1 ≤ 2 ^ 64) :
    (ptsTo p dq done ∗ ptsTo (p + BitVec.ofNat 64 done.length) dq [b]) =
      ptsTo p dq (done ++ [b]) := by
  rw [ptsTo_append (by simp; omega)]

private theorem ptsToUninit_split4 (p : BitVec 64) (a b c d : Nat) (h : a + b + c + d ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c + d) =
      (ptsToUninit p a ∗
       ptsToUninit (p + BitVec.ofNat 64 a) b ∗
       ptsToUninit (p + BitVec.ofNat 64 (a + b)) c ∗
       ptsToUninit (p + BitVec.ofNat 64 (a + b + c)) d) := by
  rw [show a + b + c + d = a + (b + (c + d)) by omega,
    ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega),
    bv64_add_nat_add, bv64_add_nat_add]

private theorem entails_prepend_empty_memcpy (p q : BitVec 64) (P : SepProp) :
    P ⊢ ptsToUninit p ([] : List (BitVec 8)).length ∗ ptsTo q .full [] ∗ P := by
  simp only [List.length_nil, ptsToUninit_zero, ptsTo_nil, emp_sepConj]; exact Entails.rfl

private theorem entails_prepend_empty_memmove (p q : BitVec 64) (P : SepProp) :
    P ⊢ ptsTo p .full [] ∗ ptsTo q .full [] ∗ P := by
  simp only [ptsTo_nil, emp_sepConj]; exact Entails.rfl

private theorem writeSlice_take_tail (tail : List (BitVec 8)) (n : Nat) (hn : n ≤ tail.length) :
    AtomSep.Pure.writeSlice tail n (AtomSep.Pure.readSlice tail 0 (tail.length - n)) =
      tail.take n ++ tail.take (tail.length - n) := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  simp only [List.drop_zero, List.length_take, Nat.min_eq_left (show tail.length - n ≤ tail.length by omega)]
  rw [show tail.drop (n + (tail.length - n)) = [] by
    rw [show n + (tail.length - n) = tail.length by omega, List.drop_length], List.append_nil]

private theorem vecU8InsertWithSize_b8_loop
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {a0 a2 a3 a4 a5 a6 a7 src0 dst0 : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {F : SepProp}
    (hne : 0 < xs.length) (hxs64 : xs.length < 2 ^ 64)
    (hCont :
      (ptsTo src0 dq xs ∗ ptsTo dst0 .full xs ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
          vecU8InsertWithSize_l2 ab post tailPost onExit 9
          [.int .w64 a0, .int .w64 a2, .int .w64 a3, .int .w64 a4,
           .int .w64 a5, .int .w64 a6, .int .w64 a7]) :
    (ptsTo src0 dq xs ∗ ptsToUninit dst0 xs.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 8
        [.int .w64 a0, .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6, .int .w64 a7,
         .int .w64 src0, .int .w64 dst0] := by
  have hgen : ∀ (rem : List (BitVec 8)) (done : List (BitVec 8)),
      0 < rem.length → done ++ rem = xs →
      (ptsTo src0 dq done ∗ ptsTo (src0 + BitVec.ofNat 64 done.length) dq rem ∗
        ptsTo dst0 .full done ∗ ptsToUninit (dst0 + BitVec.ofNat 64 done.length) rem.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 8
        [.int .w64 a0, .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6, .int .w64 a7,
         .int .w64 (src0 + BitVec.ofNat 64 done.length),
         .int .w64 (dst0 + BitVec.ofNat 64 done.length)] := by
    intro rem
    induction rem with
    | nil => intro _ h; cases h
    | cons b rest ih =>
      intro done _ hEq
      have hLen : done.length + (rest.length + 1) = xs.length := by
        have := congrArg List.length hEq; simp at this; omega
      rw [ptsTo_eq_cons (by omega), List.length_cons, ptsToUninit_eq_cons (by omega)]
      prog_steps_block
      have hSrcNext : src0 + BitVec.ofNat 64 done.length + 1#64 =
          src0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add src0 done.length 1
      have hDstNext : dst0 + BitVec.ofNat 64 done.length + 1#64 =
          dst0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add dst0 done.length 1
      rw [hSrcNext, hDstNext]
      cases rest with
      | nil =>
        have hEnd : src0 + BitVec.ofNat 64 (done.length + 1) =
            src0 + BitVec.ofNat 64 xs.length := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hLen; omega)
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = false := by
          rw [hEnd, bne_self_eq_false]
        prog_branch_false by exact hCond
        have hDone : done ++ [b] = xs := by simpa using hEq
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        rw [hDone] at hS hD
        refine Entails.trans ?_ hCont
        rw [← hS, ← hD]; simp only [ptsTo_nil, List.length_nil, ptsToUninit_zero, ptsToU8,
          Val.encodeLE]; sep_perm
      | cons b2 rest2 =>
        have hNe : src0 + BitVec.ofNat 64 (done.length + 1) ≠
            src0 + BitVec.ofNat 64 xs.length := by
          intro h
          have := (bv64_add_eq_iff (p := src0) (by omega) hxs64).mp h
          simp at hLen; omega
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = true := bne_iff_ne.mpr hNe
        prog_branch_true by exact hCond
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        have hNext := ih (done ++ [b]) (by simp) (by simpa [List.append_assoc] using hEq)
        simp only [List.length_append, List.length_singleton] at hNext
        refine Entails.trans ?_ hNext
        rw [← hS, ← hD]; simp only [ptsToU8, Val.encodeLE]; sep_perm
  have h0 := hgen xs [] hne rfl
  simp only [List.length_nil, ptsTo_nil, BitVec.add_zero] at h0
  exact Entails.trans (by sep_perm) h0


private theorem vecU8InsertWithSize_b11_loop
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {a0 a1 a2 a3 a4 src0 dst0 : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {F : SepProp}
    (hne : 0 < xs.length) (hxs64 : xs.length < 2 ^ 64)
    (hCont :
      (ptsTo src0 dq xs ∗ ptsTo dst0 .full xs ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
          vecU8InsertWithSize_l2 ab post tailPost onExit 12
          [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
           .int .w64 (src0 + BitVec.ofNat 64 xs.length),
           .int .w64 (dst0 + BitVec.ofNat 64 xs.length)]) :
    (ptsTo src0 dq xs ∗ ptsToUninit dst0 xs.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 11
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
         .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 src0, .int .w64 dst0] := by
  have hgen : ∀ (rem : List (BitVec 8)) (done : List (BitVec 8)),
      0 < rem.length → done ++ rem = xs →
      (ptsTo src0 dq done ∗ ptsTo (src0 + BitVec.ofNat 64 done.length) dq rem ∗
        ptsTo dst0 .full done ∗ ptsToUninit (dst0 + BitVec.ofNat 64 done.length) rem.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 11
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
         .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 (src0 + BitVec.ofNat 64 done.length),
         .int .w64 (dst0 + BitVec.ofNat 64 done.length)] := by
    intro rem
    induction rem with
    | nil => intro _ h; cases h
    | cons b rest ih =>
      intro done _ hEq
      have hLen : done.length + (rest.length + 1) = xs.length := by
        have := congrArg List.length hEq; simp at this; omega
      rw [ptsTo_eq_cons (by omega), List.length_cons, ptsToUninit_eq_cons (by omega)]
      prog_steps_block
      have hSrcNext : src0 + BitVec.ofNat 64 done.length + 1#64 =
          src0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add src0 done.length 1
      have hDstNext : dst0 + BitVec.ofNat 64 done.length + 1#64 =
          dst0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add dst0 done.length 1
      rw [hSrcNext, hDstNext]
      cases rest with
      | nil =>
        have hEnd : src0 + BitVec.ofNat 64 (done.length + 1) =
            src0 + BitVec.ofNat 64 xs.length := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hLen; omega)
        have hDstEnd : dst0 + BitVec.ofNat 64 (done.length + 1) =
            dst0 + BitVec.ofNat 64 xs.length := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hLen; omega)
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = false := by
          rw [hEnd, bne_self_eq_false]
        prog_branch_false by exact hCond
        rw [hDstEnd]
        have hDone : done ++ [b] = xs := by simpa using hEq
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        rw [hDone] at hS hD
        refine Entails.trans ?_ hCont
        rw [← hS, ← hD]; simp only [ptsTo_nil, List.length_nil, ptsToUninit_zero, ptsToU8,
          Val.encodeLE]; sep_perm
      | cons b2 rest2 =>
        have hNe : src0 + BitVec.ofNat 64 (done.length + 1) ≠
            src0 + BitVec.ofNat 64 xs.length := by
          intro h
          have := (bv64_add_eq_iff (p := src0) (by omega) hxs64).mp h
          simp at hLen; omega
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = true := bne_iff_ne.mpr hNe
        prog_branch_true by exact hCond
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        have hNext := ih (done ++ [b]) (by simp) (by simpa [List.append_assoc] using hEq)
        simp only [List.length_append, List.length_singleton] at hNext
        refine Entails.trans ?_ hNext
        rw [← hS, ← hD]; simp only [ptsToU8, Val.encodeLE]; sep_perm
  have h0 := hgen xs [] hne rfl
  simp only [List.length_nil, ptsTo_nil, BitVec.add_zero] at h0
  exact Entails.trans (by sep_perm) h0


private theorem vecU8InsertWithSize_b20_loop
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {a0 a1 a2 a3 a5 a6 src0 dst0 : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {F : SepProp}
    (hne : 0 < xs.length) (hxs64 : xs.length < 2 ^ 64)
    (hCont :
      (ptsTo src0 dq xs ∗ ptsTo dst0 .full xs ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
          vecU8InsertWithSize_l2 ab post tailPost onExit 21
          [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3,
           .int .w64 a5, .int .w64 a6, .int .w64 (dst0 + BitVec.ofNat 64 xs.length)]) :
    (ptsTo src0 dq xs ∗ ptsToUninit dst0 xs.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 20
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3,
         .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 a5, .int .w64 a6, .int .w64 src0, .int .w64 dst0] := by
  have hgen : ∀ (rem : List (BitVec 8)) (done : List (BitVec 8)),
      0 < rem.length → done ++ rem = xs →
      (ptsTo src0 dq done ∗ ptsTo (src0 + BitVec.ofNat 64 done.length) dq rem ∗
        ptsTo dst0 .full done ∗ ptsToUninit (dst0 + BitVec.ofNat 64 done.length) rem.length ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased vecInsertProg ext cfg onExit) .erased ext cfg
        vecU8InsertWithSize_l2 ab post tailPost onExit 20
        [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3,
         .int .w64 (src0 + BitVec.ofNat 64 xs.length),
         .int .w64 a5, .int .w64 a6,
         .int .w64 (src0 + BitVec.ofNat 64 done.length),
         .int .w64 (dst0 + BitVec.ofNat 64 done.length)] := by
    intro rem
    induction rem with
    | nil => intro _ h; cases h
    | cons b rest ih =>
      intro done _ hEq
      have hLen : done.length + (rest.length + 1) = xs.length := by
        have := congrArg List.length hEq; simp at this; omega
      rw [ptsTo_eq_cons (by omega), List.length_cons, ptsToUninit_eq_cons (by omega)]
      prog_steps_block
      have hSrcNext : src0 + BitVec.ofNat 64 done.length + 1#64 =
          src0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add src0 done.length 1
      have hDstNext : dst0 + BitVec.ofNat 64 done.length + 1#64 =
          dst0 + BitVec.ofNat 64 (done.length + 1) := bv64_add_nat_add dst0 done.length 1
      rw [hSrcNext, hDstNext]
      cases rest with
      | nil =>
        have hEnd : src0 + BitVec.ofNat 64 (done.length + 1) =
            src0 + BitVec.ofNat 64 xs.length := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hLen; omega)
        have hDstEnd : dst0 + BitVec.ofNat 64 (done.length + 1) =
            dst0 + BitVec.ofNat 64 xs.length := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by simp at hLen; omega)
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = false := by
          rw [hEnd, bne_self_eq_false]
        prog_branch_false by exact hCond
        rw [hDstEnd]
        have hDone : done ++ [b] = xs := by simpa using hEq
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        rw [hDone] at hS hD
        refine Entails.trans ?_ hCont
        rw [← hS, ← hD]; simp only [ptsTo_nil, List.length_nil, ptsToUninit_zero, ptsToU8,
          Val.encodeLE]; sep_perm
      | cons b2 rest2 =>
        have hNe : src0 + BitVec.ofNat 64 (done.length + 1) ≠
            src0 + BitVec.ofNat 64 xs.length := by
          intro h
          have := (bv64_add_eq_iff (p := src0) (by omega) hxs64).mp h
          simp at hLen; omega
        have hCond : (src0 + BitVec.ofNat 64 (done.length + 1) !=
            src0 + BitVec.ofNat 64 xs.length) = true := bne_iff_ne.mpr hNe
        prog_branch_true by exact hCond
        have hS := ptsTo_snoc_u8 (p := src0) (dq := dq) (done := done) (b := b) (by omega)
        have hD := ptsTo_snoc_byte (p := dst0) (dq := .full) (done := done) (b := b) (by omega)
        have hNext := ih (done ++ [b]) (by simp) (by simpa [List.append_assoc] using hEq)
        simp only [List.length_append, List.length_singleton] at hNext
        refine Entails.trans ?_ hNext
        rw [← hS, ← hD]; simp only [ptsToU8, Val.encodeLE]; sep_perm
  have h0 := hgen xs [] hne rfl
  simp only [List.length_nil, ptsTo_nil, BitVec.add_zero] at h0
  exact Entails.trans (by sep_perm) h0

/-! ## 4. Private `MidProg` Body Proof (`vecU8InsertWithSize_body_wp`) -/

private theorem vecInsertExt_has_new {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n : Nat} (hGrow : cap < len + n) :
    arm64V4Arch.hasCall (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      0 1 (v4NewSpec allocPre allocMid block (vecU8RecommendCap len cap n)) := by
  unfold vecInsertExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ (PLift.up hGrow)))))

private theorem vecInsertExt_has_memmove {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n : Nat} (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      1 2 (v4MemmoveSpec dq dstBs srcBs) := by
  unfold vecInsertExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 2 _ (dq, dstBs, srcBs))))

private theorem vecInsertExt_has_memmoveInBuf {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n : Nat}
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    arm64V4Arch.hasCall (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      1 2 (v4MemmoveInBufSpec base bufBs dstOff srcOff) := by
  unfold vecInsertExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 2 _ (base, bufBs, dstOff, srcOff)))

private theorem vecInsertExt_has_memcpy {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n : Nat} (dq : Dfrac) (srcBs : List (BitVec 8)) :
    arm64V4Arch.hasCall (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      2 2 (v4MemcpyUninitSpec dq srcBs) := by
  unfold vecInsertExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 2 _ (dq, srcBs))

private theorem vecInsertExt_has_del {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n : Nat} (hGrow : cap < len + n) (hCapNe : cap ≠ 0) :
    arm64V4Arch.hasCall (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n)
      3 3 (v4DeleteSizedSpec allocMid allocPost block bufPtr cap) := by
  unfold vecInsertExt
  exact Arm64EnvCtx.withCallFam_self _ 3 3
    (fun _ : PLift (cap < len + n ∧ cap ≠ 0) =>
      v4DeleteSizedSpec allocMid allocPost block bufPtr cap)
    (PLift.up (And.intro hGrow hCapNe))

private theorem pack_cxxVecAtPtr_u8 {block : BitVec 64 → Nat → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcapNe : cap ≠ 0) (hle : bs.length ≤ cap) (hbufNe : bufPtr ≠ 0#64)
    (hbuf63 : bufPtr.toNat + cap < 2 ^ 63) :
    (ptsToU64 vecPtr .full bufPtr ∗
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block bufPtr cap) ⊢
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs := by
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hcapNe, ↓reduceIte, Nat.one_mul]
  rw [cxxElemsAt_vecU8_eq_ptsTo _ _ (by omega)]
  refine pure_sepConj_intro_left hvec ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 vecPtr .full bufPtr ∗
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
      (ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨hle, hbufNe, hbuf63⟩ Entails.rfl

private theorem vecU8RecommendCap_spec {len cap n : Nat}
    (hCap63 : cap < 2 ^ 63) (hLenN63 : len + n < 2 ^ 63) :
    let doubleCap := BitVec.ofNat 64 cap <<< (1 : Nat)
    let cand := if BitVec.ult (BitVec.ofNat 64 (len + n)) doubleCap then doubleCap
      else BitVec.ofNat 64 (len + n)
    (if BitVec.ult (BitVec.ofNat 64 cap) 0x3fffffffffffffff#64 then cand
      else 0x7fffffffffffffff#64) = BitVec.ofNat 64 (vecU8RecommendCap len cap n) := by
  unfold vecU8RecommendCap
  have hCapLt64 : cap < 2 ^ 64 := by omega
  have hLenNLt64 : len + n < 2 ^ 64 := by omega
  have hUltCap : BitVec.ult (BitVec.ofNat 64 cap) 0x3fffffffffffffff#64 =
      decide (cap < 2 ^ 62 - 1) := by
    rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapLt64]
  rw [hUltCap]
  by_cases hHalf : cap < 2 ^ 62 - 1
  · simp only [hHalf, decide_true, ↓reduceIte]
    have hShl : (BitVec.ofNat 64 cap <<< (1 : Nat)) = BitVec.ofNat 64 (2 * cap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapLt64,
        Nat.mod_eq_of_lt (show 2 * cap < 2 ^ 64 by omega), Nat.shiftLeft_eq]
      omega
    rw [hShl]
    have hUlt : BitVec.ult (BitVec.ofNat 64 (len + n)) (BitVec.ofNat 64 (2 * cap)) =
        decide (len + n < 2 * cap) := by
      rw [BitVec.ult]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenNLt64,
        Nat.mod_eq_of_lt (show 2 * cap < 2 ^ 64 by omega)]
    rw [hUlt]
    by_cases hCmp : len + n < 2 * cap
    · simp only [hCmp, decide_true, ↓reduceIte, Nat.max_def]
      exact congrArg (BitVec.ofNat 64) (by split <;> omega)
    · simp only [hCmp, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_def]
      exact congrArg (BitVec.ofNat 64) (by split <;> omega)
  · simp only [hHalf, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem cxxVecAtPtr_extract_len_le_cap {block : BitVec 64 → Nat → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ⊢
      ⌜bs.length ≤ cap⌝ ∗ CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs := by
  by_cases hCap0 : cap = 0
  · subst hCap0
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun hVec => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bs = [] ∧ bufPtr = 0#64⌝ ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (1 * bs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (1 * 0)))) ?_
    refine pure_sepConj_elim_left fun ⟨hBsNil, hBuf0⟩ => ?_
    refine pure_sepConj_intro_left (by simp [hBsNil]) ?_
    refine pure_sepConj_intro_left hVec ?_
    refine Entails.trans (pure_sepConj_intro_left (φ := bs = [] ∧ bufPtr = 0#64) ⟨hBsNil, hBuf0⟩ Entails.rfl) ?_
    sep_perm
  · unfold CxxVecAtPtr CxxVecBufOwn
    simp only [hCap0, ↓reduceIte]
    refine pure_sepConj_elim_left fun hVec => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1 * cap < 2 ^ 63⌝ ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (1 * bs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (1 * cap)) ∗
          CxxElemsAt 1 vecU8ElemRep bufPtr bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (1 * bs.length)) (1 * (cap - bs.length)) ∗
          block bufPtr (1 * cap))) ?_
    refine pure_sepConj_elim_left fun hBuf => ?_
    refine pure_sepConj_intro_left hBuf.1 ?_
    refine pure_sepConj_intro_left hVec ?_
    exact Entails.trans (pure_sepConj_intro_left hBuf Entails.rfl) (by sep_perm)

private theorem vecU8InsertWithSize_body_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap posIdx : Nat} {bs : List (BitVec 8)}
    {dqSrc : Dfrac} {srcBs : List (BitVec 8)}
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (vecPtr posPtr firstPtr lastPtr nBV : BitVec 64)
    (hPosLe : posIdx ≤ bs.length)
    (hPosEq : posPtr = bufPtr + BitVec.ofNat 64 posIdx)
    (hLastEq : lastPtr = firstPtr + BitVec.ofNat 64 srcBs.length)
    (hNEq : nBV = BitVec.ofNat 64 srcBs.length)
    (hFirstBnd : firstPtr.toNat + srcBs.length ≤ 2 ^ 64)
    (hTot63 : bs.length + srcBs.length < 2 ^ 63) :
    (CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
      ptsTo firstPtr dqSrc srcBs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased vecInsertProg
        (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length)
        { tlsBase := 0#64 } onExit 4 0
        [.int .w64 vecPtr, .int .w64 posPtr, .int .w64 firstPtr, .int .w64 lastPtr, .int .w64 nBV]
        (fun rets => matchGprList 1 rets fun rs =>
          match rs with
          | [ret] =>
            ∃ₛ newBuf : BitVec 64,
              ⌜ret = newBuf + BitVec.ofNat 64 posIdx⌝ ∗
              CxxVecAtPtr block 1 vecU8ElemRep vecPtr
                (vecU8InsertCap bs.length cap srcBs.length) newBuf
                (bs.take posIdx ++ srcBs ++ bs.drop posIdx) ∗
              ptsTo firstPtr dqSrc srcBs ∗
              allocPost
          | _ => ⌜False⌝) := by
  let ext := vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length
  change (CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
      ptsTo firstPtr dqSrc srcBs ∗ allocPre) ⊢
    wpProgCall arm64V4Arch .erased vecInsertProg ext { tlsBase := 0#64 } onExit 4 0 _ _
  subst hPosEq; subst hLastEq; subst hNEq
  prog_inline
  intro ab _
  prog_steps_block
  have hSltN : BitVec.slt (BitVec.ofNat 64 srcBs.length) 1#64 = decide (srcBs.length < 1) :=
    bv64_slt_ofNat (by omega) (by omega)
  by_cases hZero : srcBs.length = 0
  · -- Path 1: empty insert (`n = 0`) -> B23 -> ret
    prog_branch_true by rw [hSltN]; simp [hZero]
    prog_steps_block
    prog_reclaim
    simp only [sepConj_emp, matchGprList]
    have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hZero
    have hResEq : bs.take posIdx ++ srcBs ++ bs.drop posIdx = bs := by
      simp [hSrcNil, List.take_append_drop]
    refine Entails.trans (sepConj_mono_left _ cxxVecAtPtr_extract_len_le_cap) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun hLenLeCap => ?_
    have hFits : bs.length + srcBs.length ≤ cap := by omega
    have hInsCap : vecU8InsertCap bs.length cap srcBs.length = cap := by
      unfold vecU8InsertCap; simp [hFits]
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left rfl ?_
    rw [hInsCap, hResEq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (hNoGrow hFits))
  · -- `1 ≤ srcBs.length`: enter B1
    prog_branch_false by rw [hSltN]; simp [show ¬(srcBs.length < 1) by omega]
    -- Unpack CxxVecAtPtr header + buffer
    have hNPos : 1 ≤ srcBs.length := by omega
    conv => lhs; unfold CxxVecAtPtr CxxVecBufOwn; simp only [Nat.one_mul]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
          (if cap = 0 then ⌜bs = [] ∧ bufPtr = 0#64⌝
           else ⌜bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap < 2 ^ 63⌝ ∗
             CxxElemsAt 1 vecU8ElemRep bufPtr bs ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
             block bufPtr cap) ∗
          ptsTo firstPtr dqSrc srcBs ∗
          allocPre ∗
          midAllocaRes AtomSep.IPM.instIpmLogicAtomSep vecU8InsertWithSize_l2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun hVec => ?_
    by_cases hCap0 : cap = 0
    · -- Subcase `cap = 0`: `bs = []`, `bufPtr = 0`, MUST reallocate!
      subst hCap0
      simp only [↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜bs = [] ∧ bufPtr = 0#64⌝ ∗
          (ptsToU64 vecPtr .full bufPtr ∗
            ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 0) ∗
            ptsTo firstPtr dqSrc srcBs ∗
            allocPre ∗
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep vecU8InsertWithSize_l2.allocas ab)) ?_
      refine pure_sepConj_elim_left fun ⟨hBsNil, hBuf0⟩ => ?_
      subst hBsNil; subst hBuf0
      have hPos0 : posIdx = 0 := by simp at hPosLe; exact hPosLe
      subst hPos0
      simp only [List.length_nil, BitVec.add_zero]
      prog_steps_block
      have hSle0 : BitVec.sle (BitVec.ofNat 64 srcBs.length) 0#64 = false := by
        rw [bv64_sle_ofNat (by omega) (by omega)]; simp [show ¬(srcBs.length ≤ 0) by omega]
      prog_branch_false by exact hSle0
      prog_steps_block
      have hSltTot : BitVec.slt (BitVec.ofNat 64 srcBs.length) 0#64 = false := by
        rw [bv64_slt_ofNat (by omega) (by omega)]; simp
      prog_branch_false by exact hSltTot
      prog_alloca_split (ab 0) into [8, 8]
      prog_steps_block
      have hGrow : 0 < 0 + srcBs.length := by omega
      have hNewCapEq : vecU8RecommendCap 0 0 srcBs.length = srcBs.length := by
        unfold vecU8RecommendCap; simp
      have hNewCapExpr := vecU8RecommendCap_spec (len := 0) (cap := 0) (n := srcBs.length)
        (by omega) (by simpa using hTot63)
      have hNewCapNe : BitVec.ofNat 64 (vecU8RecommendCap 0 0 srcBs.length) ≠ 0#64 := by
        rw [hNewCapEq]
        intro h
        have hnat := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)] at hnat
        omega
      prog_branch_false by
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
        have hEq0 : (if (BitVec.ofNat 64 0).ult 0x3fffffffffffffff#64 = true then
            if (BitVec.ofNat 64 srcBs.length).ult (BitVec.ofNat 64 0 <<< 1) = true then
              BitVec.ofNat 64 0 <<< 1
            else BitVec.ofNat 64 srcBs.length
          else 0x7fffffffffffffff#64) = BitVec.ofNat 64 (vecU8RecommendCap 0 0 srcBs.length) := by
          simpa using hNewCapExpr
        rw [hEq0]
        exact beq_false_of_ne hNewCapNe
      prog_steps_block
      -- Call `_Znwm` in B4
      have hCapZeroSimpl : (if (0#64 : BitVec 64).ult 0x3fffffffffffffff#64 = true then
          if (BitVec.ofNat 64 srcBs.length).ult (0#64 <<< 1) = true then 0#64 <<< 1
          else BitVec.ofNat 64 srcBs.length
        else 0x7fffffffffffffff#64) = BitVec.ofNat 64 srcBs.length := by
        simpa [hNewCapEq] using hNewCapExpr
      rw [hCapZeroSimpl]
      prog_ext_call! (vecInsertExt_has_new hGrow) => newBuf
      · rw [hNewCapEq]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hNewNe, hNew63⟩ => ?_)
      prog_steps_block; prog_steps_block
      -- B14: 3 × memcpy (Call 1: srcBs, Call 2: [], Call 3: [])
      rw [hNewCapEq] at hNew63 ⊢
      -- Call 1: memcpy(newBuf + 0, firstPtr, srcBs.length)
      prog_ext_call! (vecInsertExt_has_memcpy dqSrc srcBs) => _mc1
      · exact ⟨by simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)],
               by simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; omega,
               by simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; exact hFirstBnd⟩
      prog_steps_block
      -- Call 2: memcpy(newBuf + srcBs.length, 0#64, 0)
      refine Entails.trans (entails_prepend_empty_memcpy (newBuf + BitVec.ofNat 64 srcBs.length) 0#64 _) ?_
      prog_ext_call! (vecInsertExt_has_memcpy .full []) => _mc2
      · simp; omega
      -- Call 3: memcpy(newBuf, 0#64, 0)
      prog_steps_block
      refine Entails.trans (entails_prepend_empty_memcpy newBuf 0#64 _) ?_
      prog_ext_call! (vecInsertExt_has_memcpy .full []) => _mc3
      · simp; omega
      prog_steps_block
      -- `bufPtr == 0` reduced statically in B14 -> B16 -> B23
      prog_steps_block; prog_steps_block
      prog_reclaim
      simp only [sepConj_emp, matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine pure_sepConj_intro_left (by simp) ?_
      have hInsCap : vecU8InsertCap 0 0 srcBs.length = srcBs.length := by
        unfold vecU8InsertCap vecU8RecommendCap; simp [show ¬(srcBs.length ≤ 0) by omega]
      rw [hInsCap]
      have hPack := pack_cxxVecAtPtr_u8 (block := block) (vecPtr := vecPtr) (bufPtr := newBuf)
        (cap := srcBs.length) (bs := srcBs) hVec (by omega) (Nat.le_refl _) hNewNe hNew63
      have hZero := hZeroCap hGrow rfl
      simp only [List.take_nil, List.drop_nil, List.nil_append, List.append_nil, Nat.sub_self,
        ptsToUninit_zero] at hPack ⊢
      refine Entails.trans ?_ (sepConj_mono_left _ hPack)
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ hZero))
      simp only [ptsTo_nil, Val.encodeLE, Val.as64]
      change _ ⊢ (ptsTo vecPtr .full (leBytes64 newBuf) ∗
          ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 srcBs.length)) ∗
          ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 srcBs.length)) ∗
          ptsTo newBuf .full srcBs ∗ emp ∗ block newBuf srcBs.length) ∗
        ptsTo firstPtr dqSrc srcBs ∗ allocMid
      sep_perm
    · -- Subcase `cap ≠ 0`: unpack `bs.length ≤ cap`, `bufPtr ≠ 0`, `bufPtr.toNat + cap < 2^63`
      simp only [hCap0, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap < 2 ^ 63⌝ ∗
          (ptsToU64 vecPtr .full bufPtr ∗
            ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
            CxxElemsAt 1 vecU8ElemRep bufPtr bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap ∗
            ptsTo firstPtr dqSrc srcBs ∗
            allocPre ∗
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep vecU8InsertWithSize_l2.allocas ab)) ?_
      refine pure_sepConj_elim_left fun ⟨hLenLeCap, hBufNe, hBuf63⟩ => ?_
      rw [cxxElemsAt_vecU8_eq_ptsTo _ _ (by omega)]
      have hCap63 : cap < 2 ^ 63 := by omega
      prog_steps_block
      have hSpare : (bufPtr + BitVec.ofNat 64 cap) - (bufPtr + BitVec.ofNat 64 bs.length) =
          BitVec.ofNat 64 (cap - bs.length) := bv64_add_sub_add bufPtr cap bs.length hLenLeCap
      have hSleSpare : BitVec.sle (BitVec.ofNat 64 srcBs.length) (BitVec.ofNat 64 (cap - bs.length)) =
          decide (srcBs.length ≤ cap - bs.length) := bv64_sle_ofNat (by omega) (by omega)
      by_cases hFits : bs.length + srcBs.length ≤ cap
      · -- Path 2: IN-PLACE (`bs.length + srcBs.length ≤ cap`) -> B5
        prog_branch_true by rw [hSpare, hSleSpare]; simp [show srcBs.length ≤ cap - bs.length by omega]
        prog_steps_block
        have hTailSub : (bufPtr + BitVec.ofNat 64 bs.length) - (bufPtr + BitVec.ofNat 64 posIdx) =
            BitVec.ofNat 64 (bs.length - posIdx) := bv64_add_sub_add bufPtr bs.length posIdx hPosLe
        have hSleTail : BitVec.sle (BitVec.ofNat 64 srcBs.length) (BitVec.ofNat 64 (bs.length - posIdx)) =
            decide (srcBs.length ≤ bs.length - posIdx) := bv64_sle_ofNat (by omega) (by omega)
        by_cases hLeTail : srcBs.length ≤ bs.length - posIdx
        · -- Path 2a: `srcBs.length ≤ bs.length - posIdx` -> B10 -> B11 -> B12 -> B22 -> B23
          prog_branch_true by rw [hTailSub, hSleTail]; simp [hLeTail]
          prog_steps_block
          have hShiftSrc : (bufPtr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 srcBs.length =
              bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length) :=
            bv64_add_sub_nat bufPtr bs.length srcBs.length (by omega)
          have hUgeFalse : BitVec.ule (bufPtr + BitVec.ofNat 64 bs.length)
              (bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length)) = false := by
            rw [BitVec.ule, bv64_toNat_add_ofNat (by omega), bv64_toNat_add_ofNat (by omega)]
            simp [show ¬(bufPtr.toNat + bs.length ≤ bufPtr.toNat + (bs.length - srcBs.length)) by omega]
          prog_branch_false by rw [hShiftSrc, hUgeFalse]
          -- Split `bs` at `bs.length - srcBs.length` and spare uninit into `[srcBs.length, cap - (bs.length + srcBs.length)]`
          have hBsSplit1 : ptsTo bufPtr .full bs =
              (ptsTo bufPtr .full (bs.take (bs.length - srcBs.length)) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length)) .full
                  (bs.drop (bs.length - srcBs.length))) := by
            have h := congrArg (ptsTo bufPtr .full) (List.take_append_drop (bs.length - srcBs.length) bs).symm
            rw [ptsTo_append (by simp; omega)] at h
            simpa [List.length_take, Nat.min_eq_left (show bs.length - srcBs.length ≤ bs.length by omega)] using h
          have hUninitSplit : ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) =
              (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) srcBs.length ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                  (cap - (bs.length + srcBs.length))) := by
            rw [show cap - bs.length = srcBs.length + (cap - (bs.length + srcBs.length)) by omega,
              ptsToUninit_add (by omega), bv64_add_nat_add]
          rw [hBsSplit1, hUninitSplit, hShiftSrc]
          have hDropLen : (bs.drop (bs.length - srcBs.length)).length = srcBs.length := by
            simp; omega
          have hEndEq : (bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length)) +
              BitVec.ofNat 64 (bs.drop (bs.length - srcBs.length)).length =
              bufPtr + BitVec.ofNat 64 bs.length := by
            rw [hDropLen, bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) srcBs.length =
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (bs.drop (bs.length - srcBs.length)).length by
            rw [hDropLen]]
          rw [← hEndEq]
          refine Entails.trans (by sep_perm)
            (vecU8InsertWithSize_b11_loop (dq := .full) (xs := bs.drop (bs.length - srcBs.length))
              (by rw [hDropLen]; omega) (by rw [hDropLen]; omega) ?_)
          -- B12: store newEnd, then overlapping memmove inside `bs.drop posIdx`!
          rw [hEndEq, hDropLen, bv64_add_nat_add]
          prog_steps_block
          -- Recombine `bs`, then split at `posIdx`
          have hRecomb : (ptsTo (bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length)) .full
              (bs.drop (bs.length - srcBs.length)) ∗
            ptsTo bufPtr .full (bs.take (bs.length - srcBs.length))) =
              (ptsTo bufPtr .full (bs.take posIdx) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (bs.drop posIdx)) := by
            rw [sepConj_comm, ← hBsSplit1]
            have h := congrArg (ptsTo bufPtr .full) (List.take_append_drop posIdx bs).symm
            rw [ptsTo_append (by simp; omega)] at h
            simpa [List.length_take, Nat.min_eq_left hPosLe] using h
          -- Overlapping memmove(posPtr + n, posPtr, tailLen - n) inside `ptsTo posPtr .full (bs.drop posIdx)`
          have hMoveLen : (bufPtr + BitVec.ofNat 64 bs.length) -
              (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) =
              BitVec.ofNat 64 (bs.length - (posIdx + srcBs.length)) :=
            bv64_add_sub_add bufPtr bs.length (posIdx + srcBs.length) (by omega)
          have hMoveDst : (bufPtr + BitVec.ofNat 64 bs.length) -
              BitVec.ofNat 64 (bs.length - (posIdx + srcBs.length)) =
              (bufPtr + BitVec.ofNat 64 posIdx) + BitVec.ofNat 64 srcBs.length := by
            rw [bv64_add_sub_nat bufPtr bs.length _ (by omega), bv64_add_nat_add]
            congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo (bufPtr + BitVec.ofNat 64 (bs.length - srcBs.length)) .full
                  (bs.drop (bs.length - srcBs.length)) ∗
                ptsTo bufPtr .full (bs.take (bs.length - srcBs.length))) ∗
              (ptsTo (vecPtr + 8#64) .full
                  (Val.encodeLE MemW.w64
                    (Val.int W.w64 (bufPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length))) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full
                  (bs.drop (bs.length - srcBs.length)) ∗
                ptsToU64 vecPtr .full bufPtr ∗
                ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                  (cap - (bs.length + srcBs.length)) ∗
                block bufPtr cap ∗
                ptsTo firstPtr dqSrc srcBs ∗
                allocPre ∗
                midAllocaRes AtomSep.IPM.instIpmLogicAtomSep vecU8InsertWithSize_l2.allocas ab)) ?_
          rw [hRecomb]
          prog_ext_call! (vecInsertExt_has_memmoveInBuf (bufPtr + BitVec.ofNat 64 posIdx)
              (bs.drop posIdx) srcBs.length 0) => _mm1
          · rw [hMoveLen, hMoveDst]
            refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
            · simp [Nat.mod_eq_of_lt (show bs.length - (posIdx + srcBs.length) < 2 ^ 64 by omega)]; omega
            · simp [Nat.mod_eq_of_lt (show bs.length - (posIdx + srcBs.length) < 2 ^ 64 by omega)]; omega
            · simp [Nat.mod_eq_of_lt (show bs.length - (posIdx + srcBs.length) < 2 ^ 64 by omega)]; omega
            · rw [bv64_toNat_add_ofNat (by omega)]; simp; omega
          -- Simplify writeSlice result and split off first `srcBs.length` bytes for B22 memmove
          have hMoveLenNat : ((bufPtr + BitVec.ofNat 64 bs.length) -
              (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length))).toNat =
              (bs.drop posIdx).length - srcBs.length := by
            rw [hMoveLen]
            simp [Nat.mod_eq_of_lt (show bs.length - (posIdx + srcBs.length) < 2 ^ 64 by omega)]; omega
          rw [hMoveLenNat, writeSlice_take_tail (bs.drop posIdx) srcBs.length (by simp; omega)]
          rw [ptsTo_append (by simp; omega), List.length_take,
            Nat.min_eq_left (show srcBs.length ≤ (bs.drop posIdx).length by simp; omega)]
          -- B22: disjoint memmove(posPtr, firstPtr, srcBs.length)
          prog_steps_block; prog_steps_block
          prog_ext_call! (vecInsertExt_has_memmove dqSrc
              ((bs.drop posIdx).take srcBs.length) srcBs) => _mm2
          · refine ⟨?_, ?_, ?_, ?_⟩
            · simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; omega
            · simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]
            · rw [bv64_toNat_add_ofNat (by omega)]
              simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; omega
            · simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; exact hFirstBnd
          -- B23: return posPtr
          prog_steps_block
          prog_reclaim
          simp only [sepConj_emp, matchGprList]
          -- Assemble final `bs.take posIdx ++ srcBs ++ bs.drop posIdx`
          have hDropEq : (bs.drop posIdx).take ((bs.drop posIdx).length - srcBs.length) ++
              bs.drop (bs.length - srcBs.length) = bs.drop posIdx := by
            have h1 : bs.drop (bs.length - srcBs.length) =
                (bs.drop posIdx).drop ((bs.drop posIdx).length - srcBs.length) := by
              rw [List.drop_drop]; congr 1; simp; omega
            rw [h1, List.take_append_drop]
          have hFinalBuf : (ptsTo bufPtr .full (bs.take posIdx) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full srcBs ∗
              ptsTo ((bufPtr + BitVec.ofNat 64 posIdx) + BitVec.ofNat 64 srcBs.length) .full
                ((bs.drop posIdx).take ((bs.drop posIdx).length - srcBs.length)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full
                (bs.drop (bs.length - srcBs.length))) =
              ptsTo bufPtr .full (bs.take posIdx ++ srcBs ++ bs.drop posIdx) := by
            have hTailMerge : (ptsTo ((bufPtr + BitVec.ofNat 64 posIdx) + BitVec.ofNat 64 srcBs.length) .full
                ((bs.drop posIdx).take ((bs.drop posIdx).length - srcBs.length)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full
                (bs.drop (bs.length - srcBs.length))) =
              ptsTo ((bufPtr + BitVec.ofNat 64 posIdx) + BitVec.ofNat 64 srcBs.length) .full
                (bs.drop posIdx) := by
              conv => rhs; rw [← hDropEq]
              rw [ptsTo_append (by simp; omega), bv64_add_nat_add, bv64_add_nat_add]
              simp only [List.length_take, List.length_drop,
                Nat.min_eq_left (show bs.length - posIdx - srcBs.length ≤ bs.length - posIdx by omega)]
              congr 3; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [hTailMerge]
            rw [List.append_assoc, ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
              List.length_take, Nat.min_eq_left hPosLe]
          have hInsCap : vecU8InsertCap bs.length cap srcBs.length = cap := by
            unfold vecU8InsertCap; simp [hFits]
          have hOutLen : (bs.take posIdx ++ srcBs ++ bs.drop posIdx).length = bs.length + srcBs.length := by
            simp; omega
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          refine pure_sepConj_intro_left rfl ?_
          rw [hInsCap]
          have hPack := pack_cxxVecAtPtr_u8 (block := block) (vecPtr := vecPtr) (bufPtr := bufPtr)
            (cap := cap) (bs := bs.take posIdx ++ srcBs ++ bs.drop posIdx)
            hVec hCap0 (by rw [hOutLen]; exact hFits) hBufNe hBuf63
          rw [hOutLen] at hPack
          refine Entails.trans ?_ (sepConj_mono_left _ hPack)
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (hNoGrow hFits)))
          rw [← hFinalBuf]
          simp only [Val.encodeLE, Val.as64]
          rw [bv64_add_nat_add, bv64_add_nat_add]
          change _ ⊢ (ptsToU64 vecPtr .full bufPtr ∗
              ptsTo (vecPtr + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))) ∗
              ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗ _ ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                (cap.sub (bs.length + srcBs.length)) ∗ _) ∗ _ ∗ _
          sep_perm
        · -- Path 2b: `bs.length - posIdx < srcBs.length` -> B6 -> B7/B8/B9 -> B18 -> (B23 | B19/B20/B21/B22/B23)
          prog_branch_false by rw [hTailSub, hSleTail]; simp [hLeTail]
          prog_steps_block
          have hMidNe : firstPtr + BitVec.ofNat 64 (bs.length - posIdx) ≠
              firstPtr + BitVec.ofNat 64 srcBs.length := by
            intro h
            have := (bv64_add_eq_iff (p := firstPtr) (by omega) (by omega)).mp h
            omega
          prog_branch_false by rw [hTailSub]; exact beq_false_of_ne hMidNe
          prog_steps_block
          -- Split `srcBs` at `bs.length - posIdx` and uninit spare into `[srcBs.length - (bs.length - posIdx), bs.length - posIdx, cap - (bs.length + srcBs.length)]`
          let tailLen := bs.length - posIdx
          have hSrcSplit : ptsTo firstPtr dqSrc srcBs =
              (ptsTo firstPtr dqSrc (srcBs.take tailLen) ∗
                ptsTo (firstPtr + BitVec.ofNat 64 tailLen) dqSrc (srcBs.drop tailLen)) := by
            have h := congrArg (ptsTo firstPtr dqSrc) (List.take_append_drop tailLen srcBs).symm
            rw [ptsTo_append (by simp; omega)] at h
            simpa [List.length_take, Nat.min_eq_left (show tailLen ≤ srcBs.length by omega)] using h
          have hUninitSplit : ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) =
              (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (srcBs.length - tailLen) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) tailLen ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                  (cap - (bs.length + srcBs.length))) := by
            rw [show cap - bs.length = (srcBs.length - tailLen) + (tailLen + (cap - (bs.length + srcBs.length))) by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega), bv64_add_nat_add, bv64_add_nat_add]
            congr 2
            · congr 2; exact congrArg (BitVec.ofNat 64) (by omega)
            · congr 2; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [hSrcSplit, hUninitSplit, hTailSub]
          have hDropSrcLen : (srcBs.drop tailLen).length = srcBs.length - tailLen := by simp
          have hLastEq' : (firstPtr + BitVec.ofNat 64 tailLen) +
              BitVec.ofNat 64 (srcBs.drop tailLen).length =
              firstPtr + BitVec.ofNat 64 srcBs.length := by
            rw [hDropSrcLen, bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [← hLastEq']
          rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (srcBs.length - tailLen) =
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (srcBs.drop tailLen).length by
            rw [hDropSrcLen]]
          refine Entails.trans (by sep_perm)
            (vecU8InsertWithSize_b8_loop (dq := dqSrc) (xs := srcBs.drop tailLen)
              (by rw [hDropSrcLen]; omega) (by rw [hDropSrcLen]; omega) ?_)
          -- B9 -> B18
          prog_steps_block
          prog_steps_block
          have hMidEnd : firstPtr + BitVec.ofNat 64 tailLen +
              BitVec.ofNat 64 (srcBs.drop tailLen).length + (bufPtr + BitVec.ofNat 64 posIdx) -
              firstPtr = bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length) := by
            rw [hLastEq', BitVec.add_comm (firstPtr + BitVec.ofNat 64 srcBs.length),
              ← BitVec.add_assoc, BitVec.add_comm _ firstPtr, BitVec.add_assoc,
              BitVec.add_comm firstPtr, BitVec.add_sub_cancel, bv64_add_nat_add]
          rw [hMidEnd]
          have hSltTail : BitVec.slt (BitVec.ofNat 64 tailLen) 1#64 = decide (tailLen < 1) :=
            bv64_slt_ofNat (by omega) (by omega)
          by_cases hTail0 : tailLen = 0
          · -- Append fast path (`posIdx = bs.length`) -> B23 -> ret!
            prog_branch_true by rw [hSltTail]; simp [hTail0]
            prog_steps_block
            prog_reclaim
            simp only [sepConj_emp, matchGprList]
            have hPosEqLen : posIdx = bs.length := by omega
            have hFinalBuf : (ptsTo bufPtr .full bs ∗
                ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full (srcBs.drop tailLen)) =
                ptsTo bufPtr .full (bs.take posIdx ++ srcBs ++ bs.drop posIdx) := by
              rw [hTail0, List.drop_zero, hPosEqLen, List.take_length, List.drop_length,
                List.append_nil, ptsTo_append (by omega)]
            have hSrcRecomb : (ptsTo firstPtr dqSrc (srcBs.take tailLen) ∗
                ptsTo (firstPtr + BitVec.ofNat 64 tailLen) dqSrc (srcBs.drop tailLen)) =
                ptsTo firstPtr dqSrc srcBs := hSrcSplit.symm
            have hInsCap : vecU8InsertCap bs.length cap srcBs.length = cap := by
              unfold vecU8InsertCap; simp [hFits]
            have hOutLen : (bs.take posIdx ++ srcBs ++ bs.drop posIdx).length = bs.length + srcBs.length := by
              simp; omega
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            refine pure_sepConj_intro_left rfl ?_
            rw [hInsCap]
            have hPack := pack_cxxVecAtPtr_u8 (block := block) (vecPtr := vecPtr) (bufPtr := bufPtr)
              (cap := cap) (bs := bs.take posIdx ++ srcBs ++ bs.drop posIdx)
              hVec hCap0 (by rw [hOutLen]; exact hFits) hBufNe hBuf63
            rw [hOutLen] at hPack
            refine Entails.trans ?_ (sepConj_mono_left _ hPack)
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (hNoGrow hFits)))
            rw [← hFinalBuf]
            simp only [Val.encodeLE, Val.as64, hPosEqLen]
            change _ ⊢ (ptsToU64 vecPtr .full bufPtr ∗
                ptsTo (vecPtr + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))) ∗
                ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗ _ ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                  (cap.sub (bs.length + srcBs.length)) ∗ _) ∗ _ ∗ _
            sep_perm
          · -- Mid-insert (`0 < tailLen < srcBs.length`) -> B19 -> B20 -> B21 -> B22 -> B23
            prog_branch_false by rw [hSltTail]; simp [show ¬(tailLen < 1) by omega]
            prog_steps_block
            have hSubBack : (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) -
                BitVec.ofNat 64 srcBs.length = bufPtr + BitVec.ofNat 64 posIdx := by
              rw [bv64_add_sub_nat bufPtr (posIdx + srcBs.length) srcBs.length (by omega)]
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            have hUge2 : BitVec.ule (bufPtr + BitVec.ofNat 64 bs.length)
                (bufPtr + BitVec.ofNat 64 posIdx) = false := by
              rw [BitVec.ule, bv64_toNat_add_ofNat (by omega), bv64_toNat_add_ofNat (by omega)]
              simp [show ¬(bufPtr.toNat + bs.length ≤ bufPtr.toNat + posIdx) by omega]
            prog_branch_false by rw [hSubBack, hUge2]
            -- Split `bs` at `posIdx`
            have hBsSplit2 : ptsTo bufPtr .full bs =
                (ptsTo bufPtr .full (bs.take posIdx) ∗
                  ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (bs.drop posIdx)) := by
              have h := congrArg (ptsTo bufPtr .full) (List.take_append_drop posIdx bs).symm
              rw [ptsTo_append (by simp; omega)] at h
              simpa [List.length_take, Nat.min_eq_left hPosLe] using h
            rw [hBsSplit2, hSubBack]
            have hDropBsLen : (bs.drop posIdx).length = tailLen := by simp [tailLen]
            have hEndEq2 : (bufPtr + BitVec.ofNat 64 posIdx) + BitVec.ofNat 64 (bs.drop posIdx).length =
                bufPtr + BitVec.ofNat 64 bs.length := by
              rw [hDropBsLen, bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) tailLen =
              ptsToUninit (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) (bs.drop posIdx).length by
              rw [hDropBsLen]]
            rw [← hEndEq2]
            refine Entails.trans (by sep_perm)
              (vecU8InsertWithSize_b20_loop (dq := .full) (xs := bs.drop posIdx)
                (by rw [hDropBsLen]; omega) (by rw [hDropBsLen]; omega) ?_)
            -- B21: store final `newEnd`, then 0-byte `memmove`, then B22 `memmove(posPtr, firstPtr, tailLen)`
            rw [hDropBsLen]
            simp only [bv64_add_nat_add]
            have hFinEnd : posIdx + srcBs.length + tailLen = bs.length + srcBs.length := by omega
            rw [hFinEnd]
            prog_steps_block
            have hZeroSub : (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) -
                (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) = 0#64 :=
              BitVec.sub_self _
            -- 0-byte memmove(posPtr + n, posPtr, 0)
            refine Entails.trans (entails_prepend_empty_memmove
              (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length) -
                (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length) -
                  (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length))))
              (bufPtr + BitVec.ofNat 64 posIdx) _) ?_
            prog_ext_call! (vecInsertExt_has_memmove .full [] []) => _mm0
            · simp [hZeroSub]; omega
            -- B22: memmove(posPtr, firstPtr, tailLen)
            prog_steps_block; prog_steps_block
            prog_ext_call! (vecInsertExt_has_memmove dqSrc (bs.drop posIdx) (srcBs.take tailLen)) => _mm3
            · refine ⟨?_, ?_, ?_, ?_⟩
              · simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)]
              · simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega),
                  tailLen, Nat.min_eq_left (show bs.length - posIdx ≤ srcBs.length by omega)]
              · rw [bv64_toNat_add_ofNat (by omega)]
                simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)]; omega
              · simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)]; omega
            -- B23: return posPtr
            prog_steps_block
            prog_reclaim
            simp only [sepConj_emp, matchGprList]
            have hFinalBuf : (ptsTo bufPtr .full (bs.take posIdx) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (srcBs.take tailLen) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full (srcBs.drop tailLen) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (posIdx + srcBs.length)) .full (bs.drop posIdx)) =
                ptsTo bufPtr .full (bs.take posIdx ++ srcBs ++ bs.drop posIdx) := by
              have hSrcM : (ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (srcBs.take tailLen) ∗
                  ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full (srcBs.drop tailLen)) =
                  ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full srcBs := by
                have h := congrArg (ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full)
                  (List.take_append_drop tailLen srcBs).symm
                rw [ptsTo_append (by simp; omega), bv64_add_nat_add, List.length_take,
                  Nat.min_eq_left (show tailLen ≤ srcBs.length by omega)] at h
                have hEqA : posIdx + tailLen = bs.length := by omega
                simpa [hEqA] using h.symm
              rw [← sepConj_assoc (ptsTo (bufPtr + BitVec.ofNat 64 posIdx) _ _), hSrcM]
              rw [List.append_assoc, ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
                List.length_take, Nat.min_eq_left hPosLe, bv64_add_nat_add]
            have hPosTail : posIdx + tailLen = bs.length := by omega
            have hInsCap : vecU8InsertCap bs.length cap srcBs.length = cap := by
              unfold vecU8InsertCap; simp [hFits]
            have hOutLen : (bs.take posIdx ++ srcBs ++ bs.drop posIdx).length = bs.length + srcBs.length := by
              simp; omega
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            refine pure_sepConj_intro_left rfl ?_
            rw [hInsCap]
            have hPack := pack_cxxVecAtPtr_u8 (block := block) (vecPtr := vecPtr) (bufPtr := bufPtr)
              (cap := cap) (bs := bs.take posIdx ++ srcBs ++ bs.drop posIdx)
              hVec hCap0 (by rw [hOutLen]; exact hFits) hBufNe hBuf63
            rw [hOutLen] at hPack
            refine Entails.trans ?_ (sepConj_mono_left _ hPack)
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (hNoGrow hFits)))
            rw [← hFinalBuf, hPosTail]
            simp only [ptsTo_nil, Val.encodeLE, Val.as64]
            change _ ⊢ (ptsToU64 vecPtr .full bufPtr ∗
                ptsTo (vecPtr + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))) ∗
                ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗ _ ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
                  (cap.sub (bs.length + srcBs.length)) ∗ _) ∗ _ ∗ _
            sep_perm
      · -- Path 3: REALLOCATE (`cap ≠ 0`, `cap < bs.length + srcBs.length`) -> B2 -> B3 -> B4 -> B14 -> B15 -> B16 -> B23
        have hGrow : cap < bs.length + srcBs.length := by omega
        prog_branch_false by rw [hSpare, hSleSpare]; simp [show ¬(srcBs.length ≤ cap - bs.length) by omega]
        prog_steps_block
        have hLenSub : (bufPtr + BitVec.ofNat 64 bs.length) - bufPtr = BitVec.ofNat 64 bs.length :=
          bv64_sub_add_cancel bufPtr bs.length
        have hNewLenAdd : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
            BitVec.ofNat 64 (bs.length + srcBs.length) := (BitVec.ofNat_add _ _).symm
        have hSltTot : BitVec.slt (BitVec.ofNat 64 (bs.length + srcBs.length)) 0#64 = false := by
          rw [bv64_slt_ofNat hTot63 (by omega)]; simp
        prog_branch_false by rw [hLenSub, hNewLenAdd, hSltTot]
        prog_alloca_split (ab 0) into [8, 8]
        prog_steps_block
        have hCapSub : (bufPtr + BitVec.ofNat 64 cap) - bufPtr = BitVec.ofNat 64 cap :=
          bv64_sub_add_cancel bufPtr cap
        have hPosSub : (bufPtr + BitVec.ofNat 64 posIdx) - bufPtr = BitVec.ofNat 64 posIdx :=
          bv64_sub_add_cancel bufPtr posIdx
        let newCap := vecU8RecommendCap bs.length cap srcBs.length
        have hNewCapGe : bs.length + srcBs.length ≤ newCap := by
          unfold newCap vecU8RecommendCap
          by_cases h : cap < 2 ^ 62 - 1
          · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega
          · simp only [h, ↓reduceIte]; omega
        have hNewCapLt63 : newCap < 2 ^ 63 := by
          unfold newCap vecU8RecommendCap
          by_cases h : cap < 2 ^ 62 - 1
          · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega
          · simp only [h, ↓reduceIte]; omega
        have hNewCapExpr := vecU8RecommendCap_spec (len := bs.length) (cap := cap) (n := srcBs.length)
          hCap63 hTot63
        have hNewCapNe : BitVec.ofNat 64 newCap ≠ 0#64 := by
          intro h
          have hnat := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show newCap < 2 ^ 64 by omega)] at hnat
          omega
        prog_branch_false by
          rw [hCapSub, hLenSub, hNewLenAdd]
          simpa [newCap, hNewCapExpr] using beq_false_of_ne hNewCapNe
        prog_steps_block
        -- B4: call `_Znwm(newCap)`
        rw [hCapSub, hLenSub, hNewLenAdd, hNewCapExpr]
        prog_ext_call! (vecInsertExt_has_new hGrow) => newBuf
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hNewNe, hNew63⟩ => ?_)
        prog_steps_block; prog_steps_block
        -- Split `ptsToUninit newBuf newCap` into 4 slices and `ptsTo bufPtr .full bs` into `take`/`drop`
        have hUninit4 : ptsToUninit newBuf newCap =
            (ptsToUninit newBuf posIdx ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 posIdx) srcBs.length ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (posIdx + srcBs.length)) (bs.length - posIdx) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + srcBs.length))
                (newCap - (bs.length + srcBs.length))) := by
          have hEqN : posIdx + srcBs.length + (bs.length - posIdx) + (newCap - (bs.length + srcBs.length)) =
              newCap := by omega
          have h := ptsToUninit_split4 newBuf posIdx srcBs.length (bs.length - posIdx)
            (newCap - (bs.length + srcBs.length)) (by omega)
          rw [hEqN, show posIdx + srcBs.length + (bs.length - posIdx) = bs.length + srcBs.length by omega] at h
          exact h
        have hBsSplit : ptsTo bufPtr .full bs =
            (ptsTo bufPtr .full (bs.take posIdx) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (bs.drop posIdx)) := by
          have h := congrArg (ptsTo bufPtr .full) (List.take_append_drop posIdx bs).symm
          rw [ptsTo_append (by simp; omega)] at h
          simpa [List.length_take, Nat.min_eq_left hPosLe] using h
        rw [hUninit4, hBsSplit, hPosSub]
        -- B14 Call 1: memcpy(newBuf + posIdx, firstPtr, srcBs.length)
        prog_ext_call! (vecInsertExt_has_memcpy dqSrc srcBs) => _mc1
        · refine ⟨by simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)],
                  by rw [bv64_toNat_add_ofNat (by omega)]
                     simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; omega,
                  by simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]; exact hFirstBnd⟩
        prog_steps_block
        -- B14 Call 2: memcpy(newBuf + (posIdx + srcBs.length), bufPtr + posIdx, bs.length - posIdx)
        have hSufDst : newBuf + BitVec.ofNat 64 posIdx + BitVec.ofNat 64 srcBs.length =
            newBuf + BitVec.ofNat 64 (posIdx + srcBs.length) := bv64_add_nat_add newBuf posIdx srcBs.length
        have hSufLen : (bufPtr + BitVec.ofNat 64 bs.length) - (bufPtr + BitVec.ofNat 64 posIdx) =
            BitVec.ofNat 64 (bs.length - posIdx) := bv64_add_sub_add bufPtr bs.length posIdx hPosLe
        rw [hSufDst, hSufLen]
        rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (posIdx + srcBs.length)) (bs.length - posIdx) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (posIdx + srcBs.length)) (bs.drop posIdx).length by simp]
        prog_ext_call! (vecInsertExt_has_memcpy .full (bs.drop posIdx)) => _mc2
        · refine ⟨by simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)],
                  by rw [bv64_toNat_add_ofNat (by omega)]
                     simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)]; omega,
                  by rw [bv64_toNat_add_ofNat (by omega)]
                     simp [Nat.mod_eq_of_lt (show bs.length - posIdx < 2 ^ 64 by omega)]; omega⟩
        prog_steps_block
        -- B14 Call 3: memcpy(newBuf, bufPtr, posIdx)
        rw [show ptsToUninit newBuf posIdx = ptsToUninit newBuf (bs.take posIdx).length by
          simp [Nat.min_eq_left hPosLe]]
        prog_ext_call! (vecInsertExt_has_memcpy .full (bs.take posIdx)) => _mc3
        · refine ⟨by simp [Nat.mod_eq_of_lt (show posIdx < 2 ^ 64 by omega),
                        Nat.min_eq_left hPosLe],
                  by simp [Nat.mod_eq_of_lt (show posIdx < 2 ^ 64 by omega)]; omega,
                  by simp [Nat.mod_eq_of_lt (show posIdx < 2 ^ 64 by omega)]; omega⟩
        prog_steps_block
        -- Check `bufPtr == 0`: FALSE -> B15 (`_ZdlPvm`)
        prog_branch_false by exact beq_false_of_ne hBufNe
        prog_steps_block
        -- Reclaim old buffer `[bufPtr .. bufPtr + cap)` into `|==> ptsToUninit bufPtr cap`
        have hOldReclaim : (ptsTo bufPtr .full (bs.take posIdx) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (bs.drop posIdx) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
            |==> ptsToUninit bufPtr cap := by
          rw [← sepConj_assoc, ← hBsSplit]
          exact AtomSep.IPM.ptsTo_reclaim_vec_prefix (by omega) (by omega)
        -- B15: call `_ZdlPvm(bufPtr, cap)`
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsTo bufPtr .full (bs.take posIdx) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 posIdx) .full (bs.drop posIdx) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
              block bufPtr cap ∗ allocMid) ∗ _) ?_
        refine wpProgOps_call_ext_bupd rfl (vecInsertExt_has_del hGrow hCap0)
          (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hOldReclaim))
            (Entails.trans (sepConj_mono_left _ (bupd_frame_r _ _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_left _ (by
                simp only [v4DeleteSizedSpec, mkV4GprSpec, envGetList]
                exact pure_sepConj_intro_left ⟨rfl, rfl, hBufNe⟩ Entails.rfl)))))) ?_
        intro rets
        simp only [v4DeleteSizedSpec, mkV4GprSpec]
        rcases rets with _ | ⟨_, _⟩
        rotate_left
        · simp only [matchGprList]
          exact pure_sepConj_elim_left False.elim
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, matchGprList, List.reverse_nil, List.nil_append]
        -- B15 -> B16 -> B23 -> ret
        prog_steps_block
        prog_steps_block
        prog_reclaim
        simp only [matchGprList]
        have hFinalBuf : (ptsTo newBuf .full (bs.take posIdx) ∗
            ptsTo (newBuf + BitVec.ofNat 64 posIdx) .full srcBs ∗
            ptsTo (newBuf + BitVec.ofNat 64 (posIdx + srcBs.length)) .full (bs.drop posIdx)) =
            ptsTo newBuf .full (bs.take posIdx ++ srcBs ++ bs.drop posIdx) := by
          rw [List.append_assoc, ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
            List.length_take, Nat.min_eq_left hPosLe, bv64_add_nat_add]
        have hNewEndEq : newBuf + BitVec.ofNat 64 (posIdx + srcBs.length) +
            BitVec.ofNat 64 (bs.length - posIdx) =
            newBuf + BitVec.ofNat 64 (bs.length + srcBs.length) := by
          rw [bv64_add_nat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        have hInsCap : vecU8InsertCap bs.length cap srcBs.length = newCap := by
          unfold vecU8InsertCap; simp [show ¬(bs.length + srcBs.length ≤ cap) by omega, newCap]
        have hOutLen : (bs.take posIdx ++ srcBs ++ bs.drop posIdx).length = bs.length + srcBs.length := by
          simp; omega
        refine Entails.trans ?_ (sepExists_intro _ newBuf)
        refine pure_sepConj_intro_left rfl ?_
        rw [hInsCap]
        have hPack := pack_cxxVecAtPtr_u8 (block := block) (vecPtr := vecPtr) (bufPtr := newBuf)
          (cap := newCap) (bs := bs.take posIdx ++ srcBs ++ bs.drop posIdx)
          hVec (by omega) (by rw [hOutLen]; exact hNewCapGe) hNewNe hNew63
        rw [hOutLen] at hPack
        refine Entails.trans ?_ (sepConj_mono_left _ hPack)
        rw [← hFinalBuf, hNewEndEq]
        dsimp only [Val.encodeLE, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        change _ ⊢ (ptsTo vecPtr .full (leBytes64 newBuf) ∗
            ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (bs.length + srcBs.length))) ∗
            ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 newCap)) ∗ _ ∗ _ ∗ _) ∗ _ ∗ _
        sep_perm

private theorem vecU8InsertWithSize_callSpec_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap posIdx : Nat} {bs : List (BitVec 8)}
    {dqSrc : Dfrac} {srcBs : List (BitVec 8)} {stackNeed : Nat}
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost) :
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 5 1
        (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
          stackNeed)).pre args ⊢
      wpProgCall arm64V4Arch .erased vecInsertProg
        (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length)
        { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 args
        ((V4CallSpec.ofCallSpecExact 0 5 1
          (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
            stackNeed)).post args) := by
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecU8InsertWithSizeCallSpec, CallSpec.fn5]
  refine matchGprList_elim 5 args _
    (fun a => wpProgCall arm64V4Arch .erased vecInsertProg
      (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length)
      { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 5 a fun xs => matchGprList 1 rets fun rs =>
        ∃ₛ newBuf : BitVec 64,
          ⌜CallSpec.a64 (rs.map AbiVal.gpr) 0 = newBuf + BitVec.ofNat 64 posIdx⌝ ∗
          CxxVecAtPtr block 1 vecU8ElemRep (CallSpec.a64 (xs.map AbiVal.gpr) 0)
            (vecU8InsertCap bs.length cap srcBs.length) newBuf
            (bs.take posIdx ++ srcBs ++ bs.drop posIdx) ∗
          ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 2) dqSrc srcBs ∗
          allocPost))
    fun xs hLen => ?_
  rcases xs with _ | ⟨vecPtr, _ | ⟨posPtr, _ | ⟨firstPtr, _ | ⟨lastPtr, _ | ⟨nBV, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hLen <;> try omega
  dsimp only [List.map, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hPosLe, hPosEq, hLastEq, hNEq, hFirstBnd, hTot63⟩ => ?_
  refine Entails.trans
    (vecU8InsertWithSize_body_wp (onExit := fun o _ => onExit o) (pl := pl)
      (entry := entry) (block := block) (allocPre := allocPre) (allocMid := allocMid)
      (allocPost := allocPost) (bufPtr := bufPtr) (cap := cap) (posIdx := posIdx) (bs := bs)
      (dqSrc := dqSrc) (srcBs := srcBs) hNoGrow hZeroCap
      vecPtr posPtr firstPtr lastPtr nBV hPosLe hPosEq hLastEq hNEq hFirstBnd hTot63) ?_
  refine wpProgCall_mono arm64V4Arch .erased vecInsertProg
    (vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length)
    { tlsBase := 0#64 } (fun o _ => onExit o) fun rets => ?_
  refine matchGprList_elim1 (vals := rets)
    (Q := fun r => matchGprList 1 r fun rs =>
      ∃ₛ newBuf : BitVec 64,
        ⌜CallSpec.a64 (rs.map AbiVal.gpr) 0 = newBuf + BitVec.ofNat 64 posIdx⌝ ∗
        CxxVecAtPtr block 1 vecU8ElemRep vecPtr
          (vecU8InsertCap bs.length cap srcBs.length) newBuf
          (bs.take posIdx ++ srcBs ++ bs.drop posIdx) ∗
        ptsTo firstPtr dqSrc srcBs ∗
        allocPost)
    fun ret => Entails.rfl

/-! ## 5. Lowering Bridge & Allocator-Parametric Public Theorems -/

private theorem abiFlavor_beq_sysv {f : AbiFlavor} (h : (f == .sysv) = true) : f = .sysv := by
  cases f
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private theorem vecU8InsertWithSize_callees_ok :
    vecU8InsertWithSize_hints.callees.all (fun d =>
      (d.sym == 0 && d.ccId == 1 && d.target == .sym "_Znwm" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 1 && d.ccId == 2 && d.target == .sym "memmove" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 2 && d.ccId == 2 && d.target == .sym "memcpy" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 3 && d.ccId == 3 && d.target == .sym "_ZdlPvm" false && d.addend == 0 && d.flavor == .sysv)) = true := by
  decide

private theorem vecU8InsertWithSizeEh_callees_ok :
    vecU8InsertWithSizeEh_hints.callees.all (fun d =>
      (d.sym == 0 && d.ccId == 1 && d.target == .sym "_Znwm" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 1 && d.ccId == 2 && d.target == .sym "memmove" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 2 && d.ccId == 2 && d.target == .sym "memcpy" false && d.addend == 0 && d.flavor == .sysv) ||
      (d.sym == 3 && d.ccId == 3 && d.target == .sym "_ZdlPvm" false && d.addend == 0 && d.flavor == .sysv)) = true := by
  decide

private theorem vecU8InsertWithSizeEh_ccTable_eq :
    vecU8InsertWithSizeEh_ccTable = vecU8InsertWithSize_ccTable := rfl

private theorem vecU8InsertWithSize_aapcsPres :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ (aapcs64CallConv 5 1 0 0 false).preservedLocs :=
  fun _ h => h

private theorem vecU8InsertWithSize_noJump26 :
    vecU8InsertWithSizeCanonAtom.relocs.all (fun r => r.kind != .jump26) = true := by decide

private theorem vecU8InsertWithSizeEh_noJump26 :
    vecU8InsertWithSizeEhCanonAtom.relocs.all (fun r => r.kind != .jump26) = true := by decide

private theorem vecU8SymMap_live_fix (throwLenSym : String) :
    vecU8SymMap throwLenSym "_Znwm" = "_Znwm" ∧
    vecU8SymMap throwLenSym "memmove" = "memmove" ∧
    vecU8SymMap throwLenSym "memcpy" = "memcpy" ∧
    vecU8SymMap throwLenSym "_ZdlPvm" = "_ZdlPvm" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [vecU8SymMap, vecU8ThrowLengthErrorSym]

private theorem vecU8InsertWithSize_lower_liveVeneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n newStack deleteStack : Nat}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl) :
    let entry := pl.atomAddr real.id
    let ext := vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n
    let stackOf := vecInsertStackOf newStack deleteStack
    ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 5 1 0 0 false) (stackOf 4) .sysv vecU8InsertWithSize_l2 := by
  intro entry ext stackOf envCtx _ _ _ hEnvCalls
  have hMatch' := hMatch
  unfold isVecU8InsertWithSizeAtom at hMatch'
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch'
  let idMap := vectorIdMap1 canonVecU8InsertId real.id
  let symMap := vecU8SymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hFix := vecU8SymMap_live_fix throwLenSym
  have hCodeP : ctx ⊢ CodeAtomLoaded vecU8InsertWithSizeCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecU8InsertWithSize_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecU8InsertWithSizeCanonAtom vecU8InsertWithSize_hints pl' :=
    Entails.trans hVen (liveVeneers_transport_of_match
      (by change real.id = vectorIdMap1 canonVecU8InsertId real.id canonVecU8InsertId
          simp [vectorIdMap1])
      hRels vecU8Insert_liveOffset_check)
  have hCalAll : ∀ d ∈ vecU8InsertWithSize_hints.callees,
      (d.sym = 0 ∧ d.ccId = 1 ∧ d.target = .sym "_Znwm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.ccId = 2 ∧ d.target = .sym "memmove" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.ccId = 2 ∧ d.target = .sym "memcpy" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 3 ∧ d.ccId = 3 ∧ d.target = .sym "_ZdlPvm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) := by
    have hall := List.all_eq_true.mp vecU8InsertWithSize_callees_ok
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
    onExit vecU8InsertWithSizeCanonAtom pl' ctx vecU8InsertWithSize_ccTable
    (aapcs64CallConv 5 1 0 0 false) vecU8InsertWithSize_hints vecU8InsertWithSize_l1
    envCtx (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    vecU8InsertWithSize_lk0 vecU8InsertWithSize_aapcsPres vecU8InsertWithSize_l1_noTls
    hCodeP hVen' vecU8InsertWithSize_atom_ok
    (fun d hd => by
      rcases hCalAll d hd with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.le_max_left _ _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.zero_le _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.zero_le _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.le_max_right _ _)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      rcases hCalAll desc hMem with
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩ |
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.2] using hSp)
    (hTailTop := Or.inr (Or.inl vecU8InsertWithSize_noJump26))
  have hRef := L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecU8InsertWithSize_l1 {}
    (by intro _ _ h; cases h) (L2.rawTableConsistent_empty arm64V4Arch)
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := vecU8InsertWithSize_l2) (fnLo := vecU8InsertWithSize_l1)
    rfl (Entails.refl ctx) hRef hLo1
  have hEntryEq : pl'.atomAddr vecU8InsertWithSizeCanonAtom.id = ext.symAddr 4 := by
    change pl'.atomAddr canonVecU8InsertId = pl.atomAddr real.id
    simp [pl', pullPlacement0, idMap, vectorIdMap1]
  have hSnEq : vecU8InsertWithSize_hints.frameSize + Nat.max newStack deleteStack = stackOf 4 := by
    rw [vecU8InsertWithSize_frame_eq]; rfl
  rw [← hEntryEq, ← hSnEq]
  exact hLo2.forget

private theorem vecU8InsertWithSizeEh_lower_liveVeneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap len n newStack deleteStack : Nat}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl) :
    let entry := pl.atomAddr real.id
    let ext := vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap len n
    let stackOf := vecInsertStackOf newStack deleteStack
    ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 5 1 0 0 false) (stackOf 4) .sysv vecU8InsertWithSize_l2 := by
  intro entry ext stackOf envCtx _ _ _ hEnvCalls
  have hMatch' := hMatch
  unfold isVecU8InsertWithSizeEhAtom at hMatch'
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch'
  let idMap := vectorIdMap1 canonVecU8InsertEhId real.id
  let symMap := vecU8SymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hFix := vecU8SymMap_live_fix throwLenSym
  have hCodeP : ctx ⊢ CodeAtomLoaded vecU8InsertWithSizeEhCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecU8InsertWithSizeEh_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecU8InsertWithSizeEhCanonAtom vecU8InsertWithSizeEh_hints pl' :=
    Entails.trans hVen (liveVeneers_transport_of_match
      (by change real.id = vectorIdMap1 canonVecU8InsertEhId real.id canonVecU8InsertEhId
          simp [vectorIdMap1])
      hRels vecU8InsertEh_liveOffset_check)
  have hCalAll : ∀ d ∈ vecU8InsertWithSizeEh_hints.callees,
      (d.sym = 0 ∧ d.ccId = 1 ∧ d.target = .sym "_Znwm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.ccId = 2 ∧ d.target = .sym "memmove" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.ccId = 2 ∧ d.target = .sym "memcpy" false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 3 ∧ d.ccId = 3 ∧ d.target = .sym "_ZdlPvm" false ∧ d.addend = 0 ∧ d.flavor = .sysv) := by
    have hall := List.all_eq_true.mp vecU8InsertWithSizeEh_callees_ok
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
    onExit vecU8InsertWithSizeEhCanonAtom pl' ctx vecU8InsertWithSizeEh_ccTable
    (aapcs64CallConv 5 1 0 0 false) vecU8InsertWithSizeEh_hints vecU8InsertWithSizeEh_l1
    envCtx (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    vecU8InsertWithSize_lk0 vecU8InsertWithSize_aapcsPres vecU8InsertWithSizeEh_l1_noTls
    hCodeP hVen' vecU8InsertWithSizeEh_atom_ok
    (fun d hd => by
      rcases hCalAll d hd with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.le_max_left _ _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.zero_le _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.zero_le _
      · simp only [stackOf, vecInsertStackOf, hS]; exact Nat.le_max_right _ _)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      rcases hCalAll desc hMem with
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩ |
        ⟨hS, _, hT, hA, hFl⟩ | ⟨hS, _, hT, hA, hFl⟩
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.1] using hSp
      · rw [hT, hA]; refine ⟨rfl, ?_⟩
        rw [hFl] at hSig
        have hSp := hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
        simpa [ext, vecInsertExt_symAddr, vecInsertSymAddr, hS, pl', pullPlacement0,
          LinkPlacement.resolveTarget, symMap, hFix.2.2.2] using hSp)
    (hTailTop := Or.inr (Or.inl vecU8InsertWithSizeEh_noJump26))
  have hRef := L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecU8InsertWithSizeEh_l1 {}
    (by intro _ _ h; cases h) (L2.rawTableConsistent_empty arm64V4Arch)
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := vecU8InsertWithSizeEh_l2) (fnLo := vecU8InsertWithSizeEh_l1)
    rfl (Entails.refl ctx) hRef hLo1
  have hEntryEq : pl'.atomAddr vecU8InsertWithSizeEhCanonAtom.id = ext.symAddr 4 := by
    change pl'.atomAddr canonVecU8InsertEhId = pl.atomAddr real.id
    simp [pl', pullPlacement0, idMap, vectorIdMap1]
  have hSnEq : vecU8InsertWithSizeEh_hints.frameSize + Nat.max newStack deleteStack = stackOf 4 := by
    rw [vecU8InsertWithSizeEh_frame_eq]; rfl
  rw [vecU8InsertWithSize_l2_eq_eh, ← hEntryEq, ← hSnEq]
  exact hLo2.forget

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for LLVM 22 `libc++`
    `-fno-exceptions` `std::__1::vector<uint8_t>::__insert_with_size` over any matching
    `CodeAtom` (`isVecU8InsertWithSizeAtom real throwLenSym = true`), requiring only live
    veneers (`VecU8InsertLiveVeneersLoaded`, excluding the dead throw site at `+0x1fc`). -/
theorem libcxx_vecU8_insert_with_size_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) := by
  let entry := pl.atomAddr real.id
  let ext := vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length
  let stackOf := vecInsertStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    vecInsertExt_sound hNew hMemmove hMemmoveInBuf hMemcpy hDel
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 5) (nRets := 1) (sn := 112 + Nat.max newStack deleteStack)
    (fn := vecU8InsertWithSize_l2)
    (spec := vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
      (112 + Nat.max newStack deleteStack))
    hExt vecU8InsertWithSize_lk0 rfl (Nat.le_refl _)
    (vecU8InsertWithSize_lower_liveVeneers hMatch hCode hVen)
    (vecU8InsertWithSize_callSpec_wp hNoGrow hZeroCap)

/-- Placement-generic `AbiCallOk` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` using live veneers. -/
theorem libcxx_vecU8_insert_with_size_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8InsertWithSizeSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecU8_insert_with_size_liveVeneers_fnSpecAt hMatch block allocPre allocMid allocPost
      bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel)

/-- Placement-generic `FnSpecAt` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  libcxx_vecU8_insert_with_size_liveVeneers_fnSpecAt hMatch block allocPre allocMid allocPost
    bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack hCode
    (Entails.trans hVen vecU8InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel

/-- Placement-generic `AbiCallOk` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8InsertWithSizeSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecU8_insert_with_size_fnSpecAt hMatch block allocPre allocMid allocPost
      bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for LLVM 22 `libc++`
    `-fexceptions` `std::__1::vector<uint8_t>::__insert_with_size` over any matching
    `CodeAtom` (`isVecU8InsertWithSizeEhAtom real throwLenSym = true`), requiring only live
    veneers (`VecU8InsertLiveVeneersLoaded`). -/
theorem libcxx_vecU8_insert_with_size_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) := by
  let entry := pl.atomAddr real.id
  let ext := vecInsertExt pl entry block allocPre allocMid allocPost bufPtr cap bs.length srcBs.length
  let stackOf := vecInsertStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    vecInsertExt_sound hNew hMemmove hMemmoveInBuf hMemcpy hDel
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 5) (nRets := 1) (sn := 112 + Nat.max newStack deleteStack)
    (fn := vecU8InsertWithSize_l2)
    (spec := vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
      (112 + Nat.max newStack deleteStack))
    hExt vecU8InsertWithSize_lk0 rfl (Nat.le_refl _)
    (vecU8InsertWithSizeEh_lower_liveVeneers hMatch hCode hVen)
    (vecU8InsertWithSize_callSpec_wp hNoGrow hZeroCap)

/-- Placement-generic `AbiCallOk` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` using live veneers. -/
theorem libcxx_vecU8_insert_with_size_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8InsertWithSizeSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecU8_insert_with_size_eh_liveVeneers_fnSpecAt hMatch block allocPre allocMid allocPost
      bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel)

/-- Placement-generic `FnSpecAt` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCallSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  libcxx_vecU8_insert_with_size_eh_liveVeneers_fnSpecAt hMatch block allocPre allocMid allocPost
    bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack hCode
    (Entails.trans hVen vecU8InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel

/-- Placement-generic `AbiCallOk` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : bs.length + srcBs.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < bs.length + srcBs.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecU8NewSpec allocPre allocMid block (vecU8RecommendCap bs.length cap srcBs.length) newStack))
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs))
    (hDel : cap < bs.length + srcBs.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecU8DeleteSizedSpec allocMid allocPost block bufPtr cap deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8InsertWithSizeSpec block allocPre allocPost bufPtr cap posIdx bs dqSrc srcBs
        (112 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_vecU8_insert_with_size_eh_fnSpecAt hMatch block allocPre allocMid allocPost
      bufPtr cap posIdx bs dqSrc srcBs newStack deleteStack
      hCode hVen hNoGrow hZeroCap hNew hMemmove hMemmoveInBuf hMemcpy hDel)

/-! ## 6. `CxxAbiIface` Specialization Wrappers (`CxxVecAtPtr` & `CxxVecAt`) -/

/-- Remaining physical-memory budget after `std::__1::vector<uint8_t>::__insert_with_size`
    under `CxxAbiIface`. Unchanged on the in-place path; deducts `mallocPhysCost newCap` and
    (when `cap ≠ 0`) refunds `freePhysRefund cap` on reallocation. -/
@[expose] def vecU8InsertCxxAbiPhysOut (len cap n physAvail : Nat) : Nat :=
  if len + n ≤ cap then physAvail
  else
    let newCap := vecU8RecommendCap len cap n
    let afterNew := physAvail - Pure.mallocPhysCost newCap
    if cap = 0 then afterNew else afterNew + Pure.freePhysRefund cap

/-- Remaining VA-slot budget after `std::__1::vector<uint8_t>::__insert_with_size`
    under `CxxAbiIface`. Unchanged on the in-place path; deducts `mallocSlotsCost newCap`
    on reallocation. -/
@[expose] def vecU8InsertCxxAbiSlotsOut (len cap n slotsAvail : Nat) : Nat :=
  if len + n ≤ cap then slotsAvail
  else slotsAvail - Pure.mallocSlotsCost (vecU8RecommendCap len cap n)

/-- Allocation budget precondition for `std::__1::vector<uint8_t>::__insert_with_size`
    under `CxxAbiIface` (vacuously true when `len + n ≤ cap`). -/
@[expose] def VecU8InsertCxxAbiFits (len cap n physAvail slotsAvail : Nat) : Prop :=
  cap < len + n →
    let newCap := vecU8RecommendCap len cap n
    newCap ≤ Pure.MAX_MALLOC_REQ ∧
    Pure.mallocPhysCost newCap ≤ physAvail ∧
    Pure.mallocSlotsCost newCap ≤ slotsAvail

/-- `CxxAbiIface`-specialized `CallSpec` exposing the exact post-insert capacity
    `vecU8InsertCap bs.length cap srcBs.length` and buffer pointer `newBuf`. -/
@[expose] def vecU8InsertWithSizeCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : CallSpec :=
  vecU8InsertWithSizeCallSpec cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (vecU8InsertCxxAbiPhysOut bs.length cap srcBs.length physAvail)
              (vecU8InsertCxxAbiSlotsOut bs.length cap srcBs.length slotsAvail))
    bufPtr cap posIdx bs dqSrc srcBs
    (112 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)

/-- `CxxAbiIface`-specialized `CallSpec` packing the post-insert vector directly into
    `CxxVecAt cxx.Block 1 vecU8ElemRep vecPtr (bs.take posIdx ++ srcBs ++ bs.drop posIdx)`. -/
@[expose] def vecU8InsertWithSizeCxxAbiVecAtCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : CallSpec :=
  .fn5 (stackNeed := 112 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    (pre := fun vecPtr posPtr firstPtr lastPtr nBV =>
      ⌜posIdx ≤ bs.length ∧
        posPtr = bufPtr + BitVec.ofNat 64 posIdx ∧
        lastPtr = firstPtr + BitVec.ofNat 64 srcBs.length ∧
        nBV = BitVec.ofNat 64 srcBs.length ∧
        firstPtr.toNat + srcBs.length ≤ 2 ^ 64 ∧
        bs.length + srcBs.length < 2 ^ 63⌝ ∗
      CxxVecAtPtr cxx.Block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
      ptsTo firstPtr dqSrc srcBs ∗
      cxx.Heap physAvail slotsAvail)
    (post := fun vecPtr _ firstPtr _ _ _ =>
      CxxVecAt cxx.Block 1 vecU8ElemRep vecPtr (bs.take posIdx ++ srcBs ++ bs.drop posIdx) ∗
      ptsTo firstPtr dqSrc srcBs ∗
      cxx.Heap (vecU8InsertCxxAbiPhysOut bs.length cap srcBs.length physAvail)
               (vecU8InsertCxxAbiSlotsOut bs.length cap srcBs.length slotsAvail))

end

private theorem userVaLimit_lt_2_63 : USER_VA_LIMIT < 2 ^ 63 := by
  decide

private theorem maxMallocReq_lt_2_64 : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  decide

private theorem vecU8RecommendCap_pos {len cap n : Nat} (hGrow : cap < len + n) :
    1 ≤ vecU8RecommendCap len cap n := by
  unfold vecU8RecommendCap
  split
  · exact Nat.le_trans (by omega : 1 ≤ len + n) (Nat.le_max_left _ _)
  · omega

private theorem cxxAbi_vecU8NewSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {len cap n physAvail slotsAvail : Nat}
    (hGrow : cap < len + n)
    (hFits : VecU8InsertCxxAbiFits len cap n physAvail slotsAvail) :
    let newCap := vecU8RecommendCap len cap n
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8NewSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Pure.mallocPhysCost newCap)
                  (slotsAvail - Pure.mallocSlotsCost newCap))
        cxx.Block newCap cxx.newStackNeed) := by
  dsimp only
  have ⟨hReqMax, hPhys, hSlots⟩ := hFits hGrow
  have hNewPos : 1 ≤ vecU8RecommendCap len cap n := vecU8RecommendCap_pos hGrow
  have hNew64 : vecU8RecommendCap len cap n < 2 ^ 64 := Nat.lt_of_le_of_lt hReqMax maxMallocReq_lt_2_64
  refine AbiCallOk.def_iff.mpr fun rb stkCap hSp hLe => ?_
  refine Reaches.mono_pre (by
    simp only [vecU8NewSpec]
    sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 (vecU8RecommendCap len cap n)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ cxx.Heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hToNat : rb.x0.toNat = vecU8RecommendCap len cap n := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNew64]
  have hMaxEq : max rb.x0.toNat 1 = vecU8RecommendCap len cap n := by rw [hToNat]; omega
  refine Reaches.conseq ?_ (fun _ => ?_)
    (AbiCallOk.def_iff.mp (cxx.new_ok_in_ctx hCxx physAvail slotsAvail) rb stkCap hSp hLe)
  · simp only [cxxNewNonOomSpec, hMaxEq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hReqMax, hPhys, hSlots⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    simp only [cxxNewNonOomSpec, vecU8NewSpec, hMaxEq]
    refine pure_sepConj_elim_left fun ⟨hNe, _, hVa, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hNe, Nat.lt_of_le_of_lt hVa userVaLimit_lt_2_63⟩ Entails.rfl

private theorem cxxAbi_vecU8DeleteSizedSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (bufPtr : BitVec 64) (cap physMid slotsMid : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8DeleteSizedSpec (cxx.Heap physMid slotsMid)
        (cxx.Heap (physMid + Pure.freePhysRefund cap) slotsMid)
        cxx.Block bufPtr cap cxx.deleteStackNeed) := by
  have hBlk := CxxAbiIface.freeBlock_of_budget (ptr := bufPtr) (req := cap)
    (AbiCallOk.mono_ctx hCxx (cxx.delete_sized_ok (Pure.freePhysRefund cap) physMid slotsMid))
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block bufPtr cap physMid slotsMid cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hBlk
  intro rb
  simp only [vecU8DeleteSizedSpec, freeBlockBudgetSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl

private theorem vecU8InsertCxxAbi_noGrow {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {len cap n physAvail slotsAvail : Nat} (hLe : len + n ≤ cap) :
    cxx.Heap physAvail slotsAvail ⊢
      cxx.Heap (vecU8InsertCxxAbiPhysOut len cap n physAvail)
               (vecU8InsertCxxAbiSlotsOut len cap n slotsAvail) := by
  simp only [vecU8InsertCxxAbiPhysOut, vecU8InsertCxxAbiSlotsOut, hLe, ↓reduceIte]
  exact Entails.rfl

private theorem vecU8InsertCxxAbi_zeroCap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {len cap n physAvail slotsAvail : Nat} (hGrow : cap < len + n) (hCap0 : cap = 0) :
    let newCap := vecU8RecommendCap len cap n
    cxx.Heap (physAvail - Pure.mallocPhysCost newCap)
             (slotsAvail - Pure.mallocSlotsCost newCap) ⊢
      cxx.Heap (vecU8InsertCxxAbiPhysOut len cap n physAvail)
               (vecU8InsertCxxAbiSlotsOut len cap n slotsAvail) := by
  subst hCap0
  simp only [vecU8InsertCxxAbiPhysOut, vecU8InsertCxxAbiSlotsOut,
    show ¬(len + n ≤ 0) by omega, ↓reduceIte]
  exact Entails.rfl

private theorem vecU8InsertCxxAbi_growDelEq {len cap n physAvail slotsAvail : Nat}
    (hGrow : cap < len + n) (hCapNe : cap ≠ 0) :
    let newCap := vecU8RecommendCap len cap n
    vecU8InsertCxxAbiPhysOut len cap n physAvail =
      (physAvail - Pure.mallocPhysCost newCap) + Pure.freePhysRefund cap ∧
    vecU8InsertCxxAbiSlotsOut len cap n slotsAvail =
      slotsAvail - Pure.mallocSlotsCost newCap := by
  unfold vecU8InsertCxxAbiPhysOut vecU8InsertCxxAbiSlotsOut
  simp only [show ¬(len + n ≤ cap) by omega, hCapNe, ↓reduceIte, and_self]

private theorem vecU8InsertWithSize_pack_vecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl)
    {bufPtr : BitVec 64} {cap posIdx : Nat} {bs : List (BitVec 8)}
    {dqSrc : Dfrac} {srcBs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (h : ctx ⊢ FnSpecAt onExit entry
      (vecU8InsertWithSizeCxxAbiCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail)) :
    ctx ⊢ FnSpecAt onExit entry
      (vecU8InsertWithSizeCxxAbiVecAtCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) := by
  refine Entails.trans h (fnSpecAt_mono (fun _ => Entails.rfl) (fun args rets => ?_)
    (Nat.le_refl _) rfl rfl rfl)
  dsimp only [vecU8InsertWithSizeCxxAbiCallSpec, vecU8InsertWithSizeCallSpec,
    vecU8InsertWithSizeCxxAbiVecAtCallSpec, CallSpec.fn5]
  refine sepExists_elim fun newBuf => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine sepConj_mono_left _ ?_
  exact Entails.trans
    (sepExists_intro (fun b => CxxVecAtPtr cxx.Block 1 vecU8ElemRep _ _ b _) newBuf)
    (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr cxx.Block 1 vecU8ElemRep _ c b _)
      (vecU8InsertCap bs.length cap srcBs.length))

public section

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` using live veneers. -/
theorem libcxx_vecU8_insert_with_size_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  libcxx_vecU8_insert_with_size_liveVeneers_fnSpecAt hMatch cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Pure.mallocPhysCost (vecU8RecommendCap bs.length cap srcBs.length))
              (slotsAvail - Pure.mallocSlotsCost (vecU8RecommendCap bs.length cap srcBs.length)))
    (cxx.Heap (vecU8InsertCxxAbiPhysOut bs.length cap srcBs.length physAvail)
              (vecU8InsertCxxAbiSlotsOut bs.length cap srcBs.length slotsAvail))
    bufPtr cap posIdx bs dqSrc srcBs cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen
    (fun hLe => vecU8InsertCxxAbi_noGrow cxx hLe)
    (fun hGrow hCap0 => vecU8InsertCxxAbi_zeroCap cxx hGrow hCap0)
    (fun hGrow => cxxAbi_vecU8NewSpec cxx hCxx hGrow hFits)
    hMemmove hMemmoveInBuf hMemcpy
    (fun hGrow hCapNe => by
      have ⟨hP, hS⟩ := vecU8InsertCxxAbi_growDelEq (physAvail := physAvail)
        (slotsAvail := slotsAvail) hGrow hCapNe
      rw [hP, hS]
      exact cxxAbi_vecU8DeleteSizedSpec cxx hCxx bufPtr cap _ _)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  libcxx_vecU8_insert_with_size_cxxAbi_liveVeneers_fnSpecAt cxx hMatch bufPtr cap posIdx bs
    dqSrc srcBs physAvail slotsAvail hCode
    (Entails.trans hVen vecU8InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hCxx hFits hMemmove hMemmoveInBuf hMemcpy

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size`, packing the result into `CxxVecAt`. -/
theorem libcxx_vecU8_insert_with_size_cxxAbi_vecAt_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiVecAtCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  vecU8InsertWithSize_pack_vecAt cxx
    (libcxx_vecU8_insert_with_size_cxxAbi_liveVeneers_fnSpecAt cxx hMatch bufPtr cap posIdx bs
      dqSrc srcBs physAvail slotsAvail hCode hVen hCxx hFits hMemmove hMemmoveInBuf hMemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` using live veneers. -/
theorem libcxx_vecU8_insert_with_size_eh_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  libcxx_vecU8_insert_with_size_eh_liveVeneers_fnSpecAt hMatch cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Pure.mallocPhysCost (vecU8RecommendCap bs.length cap srcBs.length))
              (slotsAvail - Pure.mallocSlotsCost (vecU8RecommendCap bs.length cap srcBs.length)))
    (cxx.Heap (vecU8InsertCxxAbiPhysOut bs.length cap srcBs.length physAvail)
              (vecU8InsertCxxAbiSlotsOut bs.length cap srcBs.length slotsAvail))
    bufPtr cap posIdx bs dqSrc srcBs cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen
    (fun hLe => vecU8InsertCxxAbi_noGrow cxx hLe)
    (fun hGrow hCap0 => vecU8InsertCxxAbi_zeroCap cxx hGrow hCap0)
    (fun hGrow => cxxAbi_vecU8NewSpec cxx hCxx hGrow hFits)
    hMemmove hMemmoveInBuf hMemcpy
    (fun hGrow hCapNe => by
      have ⟨hP, hS⟩ := vecU8InsertCxxAbi_growDelEq (physAvail := physAvail)
        (slotsAvail := slotsAvail) hGrow hCapNe
      rw [hP, hS]
      exact cxxAbi_vecU8DeleteSizedSpec cxx hCxx bufPtr cap _ _)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` taking `AtomVeneersLoaded`. -/
theorem libcxx_vecU8_insert_with_size_eh_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  libcxx_vecU8_insert_with_size_eh_cxxAbi_liveVeneers_fnSpecAt cxx hMatch bufPtr cap posIdx bs
    dqSrc srcBs physAvail slotsAvail hCode
    (Entails.trans hVen vecU8InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hCxx hFits hMemmove hMemmoveInBuf hMemcpy

/-- `CxxAbiIface`-specialized `FnSpecAt` contract for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size`, packing the result into `CxxVecAt`. -/
theorem libcxx_vecU8_insert_with_size_eh_cxxAbi_vecAt_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (bs : List (BitVec 8))
    (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecU8InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecU8InsertCxxAbiFits bs.length cap srcBs.length physAvail slotsAvail)
    (hMemmove : ∀ (dq : Dfrac) (dstBs mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs mSrcBs))
    (hMemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecU8InsertWithSizeCxxAbiVecAtCallSpec cxx bufPtr cap posIdx bs dqSrc srcBs
        physAvail slotsAvail) :=
  vecU8InsertWithSize_pack_vecAt cxx
    (libcxx_vecU8_insert_with_size_eh_cxxAbi_liveVeneers_fnSpecAt cxx hMatch bufPtr cap posIdx bs
      dqSrc srcBs physAvail slotsAvail hCode hVen hCxx hFits hMemmove hMemmoveInBuf hMemcpy)

end

end VerifiedLibraries.Libcxx.Vector

