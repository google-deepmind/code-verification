/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Free
public import VerifiedLibraries.Mallocng.Proofs.V4.UnitOomIface
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# `vmaToken`-Free / `SepNoOom` `free` & Exact `GroundHoldsAt ↔ GroundHoldsAtOom` Bridge (`FreeNoVma`)

Provides:
1. `MallocngHeapNoVma γ pl`: a `vmaToken`-free, `vaSlots`-free, `physMem`-free, `oomAllowed`-free
   representation of the `mallocng` heap that satisfies both `SepNoOom` and `SepNoStop`.
2. `SepNoOom` and `SepNoStop` instances for `MallocngHeapNoVma`, `MallocngBlock`, and
   `unboundedOomBlock`.
3. `vmaToken`-free `AbiCallOk` contracts (`stackNeed := 1680`) for `__libc_free` and `free` over
   `MallocngHeapNoVma` (supporting null, single-block, and unified `freeUnitSpec` over both
   `MallocngBlock γ` and `unboundedOomBlock (MallocngBlock γ) maxReq`), requiring only
   `unlockNoopSpec .full`, `errnoLocationSpec`, and VMA-free `munmapSpec` — with no `.OutOfMemory`
   requirement on `onExit`.
4. Exact-heap ground bridge theorems (`unboundedOomHeap_to_noVma_holdsAt` and
   `noVma_to_unboundedOomHeap_holdsAtOom`, plus `MallocngIface` / `unboundedOomHeap` corollaries)
   converting between `GroundHoldsAtOom s h ((oomAllowed ∗ ∃ₛ pa sa, ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ R)`
   and `GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R)` on the exact same `GroundHeap` `h`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

public section

/-! ## 1. `MallocngHeapNoVma` & `SepNoOom` / `SepNoStop` Instances -/

/-- `vmaToken`-free, `vaSlots`-free, `physMem`-free `mallocng` heap invariant (`SepNoOom` and
    `SepNoStop`), recording that all `mmap`-backed `meta_area` pages use `.gib64` granularity so
    `vaSlots 1` + `GroundHoldsAtOom.mint_*` can losslessly restore the full OOM-mode heap on the
    exact same `GroundHeap`. -/
@[expose] def MallocngHeapNoVma (γ : GName) (pl : LinkPlacement) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      (∀ ma ∈ st.metaAreas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64)⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSepOpt false st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList (groupSepOpt none) st.groups

instance instSepNoOom_sepList {α : Type} (f : α → SepProp) [hf : ∀ x, SepNoOom (f x)] :
    ∀ xs : List α, SepNoOom (sepList f xs)
  | [] => by dsimp only [sepList]; infer_instance
  | x :: xs =>
      letI := hf x
      letI := instSepNoOom_sepList f xs
      by dsimp only [sepList]; infer_instance

instance instSepNoStop_sepList {α : Type} (f : α → SepProp) [hf : ∀ x, SepNoStop (f x)] :
    ∀ xs : List α, SepNoStop (sepList f xs)
  | [] => by dsimp only [sepList]; infer_instance
  | x :: xs =>
      letI := hf x
      letI := instSepNoStop_sepList f xs
      by dsimp only [sepList]; infer_instance

instance instSepNoOom_ErrnoOwn : SepNoOom ErrnoOwn := by
  unfold ErrnoOwn; infer_instance

instance instSepNoStop_ErrnoOwn : SepNoStop ErrnoOwn := by
  unfold ErrnoOwn; infer_instance

instance instSepNoOom_mallocCtxSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    SepNoOom (mallocCtxSep ctxAddr st) := by
  unfold mallocCtxSep; infer_instance

instance instSepNoStop_mallocCtxSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    SepNoStop (mallocCtxSep ctxAddr st) := by
  unfold mallocCtxSep; infer_instance

instance instSepNoOom_metaAreaSepOpt_false (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    SepNoOom (metaAreaSepOpt false secret ma) := by
  unfold metaAreaSepOpt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  infer_instance

instance instSepNoStop_metaAreaSepOpt_false (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    SepNoStop (metaAreaSepOpt false secret ma) := by
  unfold metaAreaSepOpt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> infer_instance

instance instSepNoOom_freeMetaNodeSep (ring : List (BitVec 64)) (pair : BitVec 64 × Nat) :
    SepNoOom (freeMetaNodeSep ring pair) := by
  rcases pair with ⟨m, i⟩
  unfold freeMetaNodeSep
  infer_instance

instance instSepNoStop_freeMetaNodeSep (ring : List (BitVec 64)) (pair : BitVec 64 × Nat) :
    SepNoStop (freeMetaNodeSep ring pair) := by
  rcases pair with ⟨m, i⟩
  unfold freeMetaNodeSep
  infer_instance

instance instSepNoOom_activeSlotPrefixSep (slot : BitVec 64) (idx remSlack baseOffUnits offUnits : Nat) :
    SepNoOom (activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits) := by
  unfold activeSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepNoStop_activeSlotPrefixSep (slot : BitVec 64) (idx remSlack baseOffUnits offUnits : Nat) :
    SepNoStop (activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits) := by
  unfold activeSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepNoOom_nestedSlotPrefixSep (slot : BitVec 64) (idx baseOffUnits offUnits : Nat) :
    SepNoOom (nestedSlotPrefixSep slot idx baseOffUnits offUnits) := by
  unfold nestedSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepNoStop_nestedSlotPrefixSep (slot : BitVec 64) (idx baseOffUnits offUnits : Nat) :
    SepNoStop (nestedSlotPrefixSep slot idx baseOffUnits offUnits) := by
  unfold nestedSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepNoOom_activeSlotSuffixSep (payloadEnd slotEnd : BitVec 64) (remSlack : Nat) :
    SepNoOom (activeSlotSuffixSep payloadEnd slotEnd remSlack) := by
  unfold activeSlotSuffixSep; split <;> (try split) <;> (try split) <;> infer_instance

instance instSepNoStop_activeSlotSuffixSep (payloadEnd slotEnd : BitVec 64) (remSlack : Nat) :
    SepNoStop (activeSlotSuffixSep payloadEnd slotEnd remSlack) := by
  unfold activeSlotSuffixSep; split <;> (try split) <;> (try split) <;> infer_instance

instance instSepNoOom_slotSep (g : Pure.GroupDesc) (pair : Pure.SlotStatus × Nat) :
    SepNoOom (slotSep g pair) := by
  rcases pair with ⟨sl, idx⟩
  unfold slotSep; dsimp only
  cases sl with
  | free oh => cases oh <;> infer_instance
  | userAlloc aid req off => infer_instance
  | nestedGroup gid preq off => infer_instance

instance instSepNoStop_slotSep (g : Pure.GroupDesc) (pair : Pure.SlotStatus × Nat) :
    SepNoStop (slotSep g pair) := by
  rcases pair with ⟨sl, idx⟩
  unfold slotSep; dsimp only
  cases sl with
  | free oh => cases oh <;> infer_instance
  | userAlloc aid req off => infer_instance
  | nestedGroup gid preq off => infer_instance

instance instSepNoOom_groupSepOpt_none (g : Pure.GroupDesc) :
    SepNoOom (groupSepOpt none g) := by
  unfold groupSepOpt optVmaToken; dsimp only; infer_instance

instance instSepNoStop_groupSepOpt_none (g : Pure.GroupDesc) :
    SepNoStop (groupSepOpt none g) := by
  unfold groupSepOpt optVmaToken; dsimp only
  split <;> (try split) <;> infer_instance

instance instSepNoOom_MallocngBlock (γ : GName) (ptr : BitVec 64) (reqSize : Nat) :
    SepNoOom (MallocngBlock γ ptr reqSize) := by
  unfold MallocngBlock; infer_instance

instance instSepNoStop_MallocngBlock (γ : GName) (ptr : BitVec 64) (reqSize : Nat) :
    SepNoStop (MallocngBlock γ ptr reqSize) := by
  unfold MallocngBlock; infer_instance

instance instSepNoOom_unboundedOomBlock (block : BitVec 64 → Nat → SepProp) (maxSingleReq : Nat)
    (ptr : BitVec 64) (req : Nat) [SepNoOom (block ptr req)] :
    SepNoOom (unboundedOomBlock block maxSingleReq ptr req) := by
  unfold unboundedOomBlock; infer_instance

instance instSepNoStop_unboundedOomBlock (block : BitVec 64 → Nat → SepProp) (maxSingleReq : Nat)
    (ptr : BitVec 64) (req : Nat) [SepNoStop (block ptr req)] :
    SepNoStop (unboundedOomBlock block maxSingleReq ptr req) := by
  unfold unboundedOomBlock; infer_instance

instance instSepNoOom_MallocngHeapNoVma (γ : GName) (pl : LinkPlacement) :
    SepNoOom (MallocngHeapNoVma γ pl) := by
  unfold MallocngHeapNoVma; infer_instance

instance instSepNoStop_MallocngHeapNoVma (γ : GName) (pl : LinkPlacement) :
    SepNoStop (MallocngHeapNoVma γ pl) := by
  unfold MallocngHeapNoVma; infer_instance

/-! ### `SepNoStop` & `SepAllocEnvVm` Instances for `Mallocng` Heaps & `unboundedOomHeap` -/

instance instSepNoStop_metaAreaSepOpt (trackVma : Bool) (secret : BitVec 64)
    (ma : Pure.MetaAreaDesc) : SepNoStop (metaAreaSepOpt trackVma secret ma) := by
  unfold metaAreaSepOpt
  split <;> (try split) <;> infer_instance

instance instSepNoStop_metaAreaSep (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    SepNoStop (metaAreaSep secret ma) := by
  unfold metaAreaSep
  split <;> (try split) <;> infer_instance

instance instSepNoStop_optVmaToken (ovg : Option VaGranularity) (base : BitVec 64) (sz : Nat) :
    SepNoStop (optVmaToken ovg base sz) := by
  cases ovg <;> unfold optVmaToken <;> infer_instance

instance instSepNoStop_groupSepOpt (ovg : Option VaGranularity) (g : Pure.GroupDesc) :
    SepNoStop (groupSepOpt ovg g) := by
  unfold groupSepOpt; dsimp only
  split <;> (try split) <;> infer_instance

instance instSepNoStop_groupSepAt (vg : VaGranularity) (g : Pure.GroupDesc) :
    SepNoStop (groupSepAt vg g) := by
  unfold groupSepAt; dsimp only
  split <;> (try split) <;> infer_instance

instance instSepNoStop_groupSep (g : Pure.GroupDesc) :
    SepNoStop (groupSep g) := by
  unfold groupSep; dsimp only
  split <;> (try split) <;> infer_instance

instance instSepNoStop_MallocngHeapCore (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepNoStop (MallocngHeapCore γ pl physAvail slotsAvail) := by
  unfold MallocngHeapCore; infer_instance

instance instSepNoStop_MallocngHeap (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepNoStop (MallocngHeap γ pl physAvail slotsAvail) := by
  unfold MallocngHeap; infer_instance

instance instSepNoStop_MallocngHeapCoreP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepNoStop (MallocngHeapCoreP P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapCoreP; infer_instance

instance instSepNoStop_MallocngHeapP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepNoStop (MallocngHeapP P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapP; infer_instance

instance instSepNoStop_unboundedOomHeapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    [∀ pa sa, SepNoStop (m.HeapCore pa sa)] :
    SepNoStop (unboundedOomHeapCore m) := by
  unfold unboundedOomHeapCore; infer_instance

instance instSepNoStop_unboundedOomHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    [∀ pa sa, SepNoStop (m.HeapCore pa sa)] :
    SepNoStop (unboundedOomHeap m) := by
  unfold unboundedOomHeap; infer_instance

instance instSepAllocEnvVmMode_sepList {gib64Only : Bool} {α : Type} (f : α → SepProp)
    [hf : ∀ x, SepAllocEnvVmMode gib64Only (f x)] :
    ∀ xs : List α, SepAllocEnvVmMode gib64Only (sepList f xs)
  | [] => by dsimp only [sepList]; infer_instance
  | x :: xs =>
      letI := hf x
      letI := instSepAllocEnvVmMode_sepList (gib64Only := gib64Only) f xs
      by dsimp only [sepList]; infer_instance

instance instSepAllocEnvVmMode_ErrnoOwn {gib64Only : Bool} :
    SepAllocEnvVmMode gib64Only ErrnoOwn := by
  unfold ErrnoOwn; infer_instance

instance instSepAllocEnvVmMode_mallocCtxSep {gib64Only : Bool} (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) :
    SepAllocEnvVmMode gib64Only (mallocCtxSep ctxAddr st) := by
  unfold mallocCtxSep; infer_instance

instance instSepAllocEnvVmAnyVa_metaAreaSepOpt (trackVma : Bool) (secret : BitVec 64)
    (ma : Pure.MetaAreaDesc) :
    SepAllocEnvVmAnyVa (metaAreaSepOpt trackVma secret ma) := by
  unfold metaAreaSepOpt; infer_instance

instance instSepAllocEnvVmMode_metaAreaSepOpt_false {gib64Only : Bool} (secret : BitVec 64)
    (ma : Pure.MetaAreaDesc) :
    SepAllocEnvVmMode gib64Only (metaAreaSepOpt false secret ma) := by
  unfold metaAreaSepOpt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  infer_instance

instance instSepAllocEnvVmAnyVa_metaAreaSep (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    SepAllocEnvVmAnyVa (metaAreaSep secret ma) := by
  unfold metaAreaSep; infer_instance

instance instSepAllocEnvVmMode_freeMetaNodeSep {gib64Only : Bool} (ring : List (BitVec 64))
    (pair : BitVec 64 × Nat) :
    SepAllocEnvVmMode gib64Only (freeMetaNodeSep ring pair) := by
  rcases pair with ⟨m, i⟩
  unfold freeMetaNodeSep; infer_instance

instance instSepAllocEnvVmMode_activeSlotPrefixSep {gib64Only : Bool} (slot : BitVec 64)
    (idx remSlack baseOffUnits offUnits : Nat) :
    SepAllocEnvVmMode gib64Only (activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits) := by
  unfold activeSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepAllocEnvVmMode_nestedSlotPrefixSep {gib64Only : Bool} (slot : BitVec 64)
    (idx baseOffUnits offUnits : Nat) :
    SepAllocEnvVmMode gib64Only (nestedSlotPrefixSep slot idx baseOffUnits offUnits) := by
  unfold nestedSlotPrefixSep; dsimp only; split <;> infer_instance

instance instSepAllocEnvVmMode_activeSlotSuffixSep {gib64Only : Bool}
    (payloadEnd slotEnd : BitVec 64) (remSlack : Nat) :
    SepAllocEnvVmMode gib64Only (activeSlotSuffixSep payloadEnd slotEnd remSlack) := by
  unfold activeSlotSuffixSep; split <;> (try split) <;> (try split) <;> infer_instance

instance instSepAllocEnvVmMode_slotSep {gib64Only : Bool} (g : Pure.GroupDesc)
    (pair : Pure.SlotStatus × Nat) :
    SepAllocEnvVmMode gib64Only (slotSep g pair) := by
  rcases pair with ⟨sl, idx⟩
  unfold slotSep; dsimp only
  cases sl with
  | free oh => cases oh <;> infer_instance
  | userAlloc aid req off => infer_instance
  | nestedGroup gid preq off => infer_instance

instance instSepAllocEnvVmAnyVa_optVmaToken (ovg : Option VaGranularity) (base : BitVec 64)
    (sz : Nat) : SepAllocEnvVmAnyVa (optVmaToken ovg base sz) := by
  cases ovg <;> unfold optVmaToken <;> infer_instance

instance instSepAllocEnvVmAnyVa_groupSepOpt (ovg : Option VaGranularity) (g : Pure.GroupDesc) :
    SepAllocEnvVmAnyVa (groupSepOpt ovg g) := by
  unfold groupSepOpt; dsimp only; infer_instance

instance instSepAllocEnvVmMode_groupSepOpt_none {gib64Only : Bool} (g : Pure.GroupDesc) :
    SepAllocEnvVmMode gib64Only (groupSepOpt none g) := by
  unfold groupSepOpt optVmaToken; dsimp only; infer_instance

instance instSepAllocEnvVmAnyVa_groupSepAt (vg : VaGranularity) (g : Pure.GroupDesc) :
    SepAllocEnvVmAnyVa (groupSepAt vg g) := by
  unfold groupSepAt; dsimp only; infer_instance

instance instSepAllocEnvVmMode_groupSep {gib64Only : Bool} (g : Pure.GroupDesc) :
    SepAllocEnvVmMode gib64Only (groupSep g) := by
  unfold groupSep; dsimp only; infer_instance

instance instSepAllocEnvVmMode_MallocngBlockWithId {gib64Only : Bool} (γ : GName) (allocId : Nat)
    (ptr : BitVec 64) (reqSize : Nat) :
    SepAllocEnvVmMode gib64Only (MallocngBlockWithId γ allocId ptr reqSize) := by
  unfold MallocngBlockWithId; infer_instance

instance instSepAllocEnvVmMode_MallocngBlock {gib64Only : Bool} (γ : GName) (ptr : BitVec 64)
    (reqSize : Nat) :
    SepAllocEnvVmMode gib64Only (MallocngBlock γ ptr reqSize) := by
  unfold MallocngBlock; infer_instance

instance instSepAllocEnvVmMode_unboundedOomBlock {gib64Only : Bool}
    (block : BitVec 64 → Nat → SepProp) (maxSingleReq : Nat) (ptr : BitVec 64) (req : Nat)
    [SepAllocEnvVmMode gib64Only (block ptr req)] :
    SepAllocEnvVmMode gib64Only (unboundedOomBlock block maxSingleReq ptr req) := by
  unfold unboundedOomBlock; infer_instance

instance instSepAllocEnvVmMode_MallocngHeapNoVma {gib64Only : Bool} (γ : GName)
    (pl : LinkPlacement) :
    SepAllocEnvVmMode gib64Only (MallocngHeapNoVma γ pl) := by
  unfold MallocngHeapNoVma; infer_instance

instance instSepAllocEnvVmAnyVa_MallocngHeapCore (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    SepAllocEnvVmAnyVa (MallocngHeapCore γ pl physAvail slotsAvail) := by
  unfold MallocngHeapCore; infer_instance

instance instSepAllocEnvVmAnyVa_MallocngHeap (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    SepAllocEnvVmAnyVa (MallocngHeap γ pl physAvail slotsAvail) := by
  unfold MallocngHeap; infer_instance

instance instSepAllocEnvVmAnyVa_MallocngHeapCoreP (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    SepAllocEnvVmAnyVa (MallocngHeapCoreP P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapCoreP; infer_instance

instance instSepAllocEnvVmAnyVa_MallocngHeapP (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    SepAllocEnvVmAnyVa (MallocngHeapP P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapP; infer_instance

/-- Any `MallocngHeapCore` with `1 ≤ slotsAvail` satisfies `SepAllocEnvVm`, enabling projection
    through `toDslAtOomEnvVm` into `Specs.Dsl.RustAbi.AllocIfaceFor.heapEnvVm`. -/
theorem sepAllocEnvVm_MallocngHeapCore (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (hsa : 1 ≤ slotsAvail) :
    SepAllocEnvVm (MallocngHeapCore γ pl physAvail slotsAvail) := by
  refine SepAllocEnvVm.of_anyVa_vaSlots1 ?_
  unfold MallocngHeapCore
  refine sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun slotsExtra => sepExists_elim fun _ => ?_
  have hadd : slotsAvail + slotsExtra = 1 + (slotsAvail - 1 + slotsExtra) := by omega
  rw [hadd, vaSlots_add]
  sep_frame

/-- Any `MallocngHeap` with `1 ≤ slotsAvail` satisfies `SepAllocEnvVm`. -/
theorem sepAllocEnvVm_MallocngHeap (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (hsa : 1 ≤ slotsAvail) :
    SepAllocEnvVm (MallocngHeap γ pl physAvail slotsAvail) := by
  rw [MallocngHeap_eq_errno_sep]
  haveI := sepAllocEnvVm_MallocngHeapCore γ pl physAvail slotsAvail hsa
  infer_instance

/-- Any `MallocngHeapCoreP P` with `1 ≤ slotsAvail` satisfies `SepAllocEnvVm`. -/
theorem sepAllocEnvVm_MallocngHeapCoreP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (hsa : 1 ≤ slotsAvail) :
    SepAllocEnvVm (MallocngHeapCoreP P γ pl physAvail slotsAvail) := by
  refine SepAllocEnvVm.of_anyVa_vaSlots1 ?_
  unfold MallocngHeapCoreP
  refine sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun slotsExtra => sepExists_elim fun _ => ?_
  have hadd : slotsAvail + slotsExtra = 1 + (slotsAvail - 1 + slotsExtra) := by omega
  rw [hadd, vaSlots_add]
  sep_frame

/-- Any `MallocngHeapP P` with `1 ≤ slotsAvail` satisfies `SepAllocEnvVm`. -/
theorem sepAllocEnvVm_MallocngHeapP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (hsa : 1 ≤ slotsAvail) :
    SepAllocEnvVm (MallocngHeapP P γ pl physAvail slotsAvail) := by
  rw [MallocngHeapP_eq_errno_sep]
  haveI := sepAllocEnvVm_MallocngHeapCoreP P γ pl physAvail slotsAvail hsa
  infer_instance

/-- Generic `SepAllocEnvVm` lift for `unboundedOomHeapCore m` whenever `m.HeapCore pa sa`
    satisfies `SepAllocEnvVm` for `1 ≤ sa`. -/
theorem sepAllocEnvVm_unboundedOomHeapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hCore : ∀ pa sa, 1 ≤ sa → SepAllocEnvVm (m.HeapCore pa sa)) :
    SepAllocEnvVm (unboundedOomHeapCore m) := by
  unfold unboundedOomHeapCore
  haveI : ∀ pa sa, SepAllocEnvVm (⌜1 ≤ sa⌝ ∗ m.HeapCore pa sa) :=
    fun pa sa => SepAllocEnvVmMode.of_pure_sep (hCore pa sa)
  infer_instance

/-- Generic `SepAllocEnvVm` lift for `unboundedOomHeap m` whenever `m.HeapCore pa sa`
    satisfies `SepAllocEnvVm` for `1 ≤ sa`. -/
theorem sepAllocEnvVm_unboundedOomHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hCore : ∀ pa sa, 1 ≤ sa → SepAllocEnvVm (m.HeapCore pa sa)) :
    SepAllocEnvVm (unboundedOomHeap m) := by
  unfold unboundedOomHeap
  haveI := sepAllocEnvVm_unboundedOomHeapCore m hCore
  infer_instance

/-! ## 2. `vmaToken`-Free `free` & `__libc_free` Proofs (`stackNeed := 1680`) -/

end

private theorem abiCallOk_absorb_pers_noVma {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] [SepPersistent R]
    {spec : AbiSpec} (hR : ctx ⊢ R)
    (hOk : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => R ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  apply Reaches.dupl_pers
  refine Reaches.mono_pre ?_ (hOk rb0 spec.stackNeed hsp0 (Nat.le_refl _))
  dsimp only
  exact Entails.trans (sepConj_mono hR Entails.rfl) (by sep_perm)

private theorem fnSpecAt_unlockNoopV4Spec_of_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hUnlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__unlock")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 1632 .sysv) unlockNoopV4Spec) := by
  have hArgs10 : ∀ rb : MachineRegs, readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := fun _ => rfl
  have hRets10 : ∀ rb : MachineRegs, readCallConvRets cc1_0 rb = [] := fun _ => rfl
  refine fnSpecAt_of_abiCallOk_seam (callConvToCallSig?_cc1_0 1632)
    (by dsimp [unlockNoopSpec]; decide) ?_ ?_ hUnlock
  · intro rb
    rw [hArgs10]
    dsimp only [unlockNoopV4Spec, unlockNoopSpec, argAt,
      List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    exact Entails.rfl
  · intro rb rb' _
    rw [hArgs10, hRets10]
    dsimp only [unlockNoopV4Spec, unlockNoopSpec, argAt,
      List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left rfl Entails.rfl

private theorem fnSpecAt_errnoLocationV4Spec_of_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 1632 .sysv) (errnoLocationV4Spec tp)) := by
  have hRets01 : ∀ rb : MachineRegs, readCallConvRets cc0_1 rb = [.int .w64 rb.x0] := fun _ => rfl
  refine fnSpecAt_of_abiCallOk_seam (callConvToCallSig?_cc0_1 1632)
    (by dsimp [errnoLocationSpec]; decide) ?_ ?_ hErrno
  · intro rb
    dsimp only [errnoLocationV4Spec, errnoLocationSpec]
    exact Entails.rfl
  · intro rb rb' _
    rw [hRets01]
    dsimp only [errnoLocationV4Spec, errnoLocationSpec]
    rw [sepConj_comm]
    apply pure_sepConj_elim_left; intro hx0
    rw [hx0]; exact pure_sepConj_intro_left rfl Entails.rfl

private def libcFreeSymAddrNoVma (pl : LinkPlacement) : SymId → BitVec 64 := fun sym =>
  if sym = lfSymMallocContext then pl.atomAddr malloc_contextAtom.id
  else if sym = lfSymSizeClasses then pl.atomAddr malloc_size_classesAtom.id
  else if sym = lfSymLibc then pl.symAddr "__libc"
  else if sym = lfSymMallocLock then pl.atomAddr malloc_lockAtom.id
  else if sym = lfCallNontrivialFree then pl.symAddr "nontrivial_free"
  else if sym = lfCallUnlock then pl.symAddr "__unlock"
  else if sym = lfCallErrno then pl.symAddr "__errno_location"
  else if sym = lfCallMunmap then pl.symAddr "munmap"
  else if sym = lfCallLock then pl.symAddr "__lock"
  else if sym = lfSymSelf then pl.atomAddr libc_freeAtom.id
  else 0#64

private theorem libcFree_noVma_abiCallOk_of_wp {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    {envCtx : Arm64EnvCtx} {spec : AbiSpec}
    (hSym : envCtx.symAddr = libcFreeSymAddrNoVma pl)
    (hCcs : envCtx.callConvs = mallocngCallConvs)
    (hExt : Arm64ExtSound onExit ctx envCtx libcFreeStackOf .sysv)
    (preX0 : BitVec 64 → SepProp) (post0 : SepProp)
    (hstack : 1680 ≤ spec.stackNeed)
    (hPre : ∀ rb : MachineRegs, spec.pre rb ⊢ preX0 rb.x0)
    (hPost : ∀ rb rb' : MachineRegs, post0 ⊢ spec.post rb rb')
    (hWp : ∀ (x0 : BitVec 64) (ab : AllocaId → BitVec 64),
      (preX0 x0 ∗ allocaRes libcFreeV4Fn.allocas ab) ⊢
        wpBlockTerm (libcFreeArch envCtx { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          envCtx { tlsBase := 0#64 } libcFreeV4Fn ab
          (fun _ => |==> (allocaRes libcFreeV4Fn.allocas ab ∗ post0))
          (fun _ => |==> (allocaRes libcFreeV4Fn.allocas ab ∗ post0))
          (fun o _ => onExit o) 0 [.int .w64 x0]) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId1_0
    pre := fun args => match args with | [.int .w64 x0] => preX0 x0 | _ => ⌜False⌝
    post := fun _ _ => post0
  }
  have hLinked : Arm64ProgLinked onExit ctx libcFreeProg envCtx libcFreeStackOf .sysv := {
    extSound := fun s cId c sig sp _ hCall hLk hSig => hExt s cId c sig sp hCall hLk hSig
    fnLower := fun s mf cc envCtx' hLk hCc hSym' _ _ hEnv => by
      by_cases hEq : s = lfSymSelf
      · subst hEq
        rw [libcFreeProg, MidProg.lookup_add_eq] at hLk; cases hLk
        rw [hCcs] at hCc
        have hCcEq : cc = cc1_0 := Option.some.inj (hCc.symm.trans rfl)
        subst hCcEq
        rw [hSym]
        exact libc_free_v4_lower (onExit := onExit) hpl hcode_lf envCtx'
          (by rw [hSym', hSym]; rfl) (by rw [hSym', hSym]; rfl)
          (by rw [hSym', hSym]; rfl) (by rw [hSym', hSym]; rfl)
          (fun sig sp hSig hCall => by
            have h := hEnv lfCallNontrivialFree ccId2_2 cc2_2 sig sp (by rw [hCcs]; rfl) hSig hCall
            rw [hSym] at h; exact h)
          (fun sig sp hSig hCall => by
            have h := hEnv lfCallUnlock ccId1_0 cc1_0 sig sp (by rw [hCcs]; rfl) hSig hCall
            rw [hSym] at h; exact h)
          (fun sig sp hSig hCall => by
            have h := hEnv lfCallErrno ccId0_1 cc0_1 sig sp (by rw [hCcs]; rfl) hSig hCall
            rw [hSym] at h; exact h)
          (fun sig sp hSig hCall => by
            have h := hEnv lfCallMunmap ccId2_1 cc2_1 sig sp (by rw [hCcs]; rfl) hSig hCall
            rw [hSym] at h; exact h)
          (fun sig sp hSig hCall => by
            have h := hEnv lfCallLock ccId1_0 cc1_0 sig sp (by rw [hCcs]; rfl) hSig hCall
            rw [hSym] at h; exact h)
      · rw [libcFreeProg, MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLk
        cases hLk
  }
  have hOk := abiCallOk_of_wpProgCall (tp := 0#64) (sym := lfSymSelf) (ccId := ccId1_0)
    (spec := v4Spec) hLinked (by rw [hCcs]; rfl) (callConvToCallSig?_cc1_0 1680) fun args => by
    cases args with
    | nil => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
    | cons a rest =>
      cases a with
      | int w x0 =>
        cases w with
        | w64 =>
          cases rest with
          | nil =>
            refine Entails.trans ?_ (wpProgCall_unfold arm64V4Arch .erased libcFreeProg envCtx
              { tlsBase := 0#64 } (fun o _ => onExit o) lfSymSelf ccId1_0 [.int .w64 x0] (fun _ => post0))
            unfold wpProgCallStep
            rw [show libcFreeProg.fns lfSymSelf = some libcFreeMidFn by rfl]
            dsimp only
            refine Entails.trans ?_ (uninitBupd_intro arm64V4Arch.logic _)
            refine pure_sepConj_intro_left rfl ?_
            refine sepForall_intro fun ab => sepImp_intro ?_
            rw [sepConj_comm]; refine pure_sepConj_elim_left fun _ => sepImp_intro ?_
            exact Entails.trans (hWp x0 ab) (uninitBupd_intro arm64V4Arch.logic _)
          | cons _ _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
        | _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
      | _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)
  have hEntry : envCtx.symAddr lfSymSelf = pl.symAddr "__libc_free" := by
    rw [hSym, hpl.sym_libc_free]; rfl
  rw [hEntry] at hOk
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc1_0 1680 v4Spec)
    hstack (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hOk

private theorem freeBlockSlotOpenPostSepOpt_to_open {ovg : Option VaGranularity} {γ : GName}
    {pl : LinkPlacement} {st : Pure.MallocngState} {ptr : BitVec 64}
    {gPos idx allocId req off : Nat} {retiredIds : List Nat} {physB slotsB : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    freeBlockSlotOpenPostSepOpt ovg γ pl st gPos idx allocId req off retiredIds physB slotsB ⊢
      (∃ₛ aid : Nat, freeBlockOpenPostSepOpt ovg γ pl st ptr aid req retiredIds physB slotsB) := by
  unfold freeBlockSlotOpenPostSepOpt freeBlockOpenPostSepOpt
  refine sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  apply pure_sepConj_elim_left; rintro ⟨hpost, hma⟩
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ gPos)
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ off)
  refine Entails.trans ?_ (sepExists_intro _ hgPos)
  refine Entails.trans ?_ (sepExists_intro _ hidx)
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ unmapPages)
  exact pure_sepConj_intro_left ⟨hsl, hptr, hpost, hma⟩ Entails.rfl

public section

/-- Open-state `vmaToken`-free `AbiSpec` for `__libc_free(ptr)` (`stackNeed ≥ 1680`). -/
@[expose] def freeBlockOpenNoVmaSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState) (retiredIds : List Nat)
    (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepOpt none pl st 0 0 ∗
    sepList (groupSepOpt none) st.groups
  post := fun _ _ =>
    ∃ₛ allocId : Nat, freeBlockOpenPostSepOpt none γ pl st ptr allocId req retiredIds 0 0

#derive_abi_frames freeBlockOpenNoVmaSpec

/-- Core `vmaToken`-free open-state `AbiCallOk` for `__libc_free(ptr)` (`ptr ≠ 0#64`), requiring
    only `unlockNoopSpec .full`, `errnoLocationSpec`, and VMA-free `munmapSpec` (no `vmaToken`,
    no `vaSlots`, no `physMem`, no `oomAllowed`). -/
theorem libc_free_block_open_noVma_of_deps_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (h_unlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (h_errno : ∀ tp : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (h_munmap : ∀ (P : SepProp) (refund : Nat),
      AbiCallOk onExit (pl.symAddr "munmap") ctx (munmapSpec P refund))
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState) (retiredIds : List Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenNoVmaSpec γ pl ptr req st retiredIds stackNeed) := by
  refine abiCallOk_absorb_pers_noVma (R := RODataAtomLoaded malloc_size_classesAtom pl) hsc_ro ?_
  refine abiCallOk_absorb_pers_noVma (R := ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) hnl0 ?_
  let envCtx : Arm64EnvCtx := {
    symAddr := libcFreeSymAddrNoVma pl
    calls := fun sym ccId s =>
      (sym = lfCallNontrivialFree ∧ ccId = ccId2_2 ∧
        ∃ (st1 : Pure.MallocngState) (gPos idx : Nat) (hvac : Pure.VacatedSlotState st1 gPos idx)
          (FGhost : SepProp),
          s = nontrivialFreeBupdV4SpecOpt none pl st1 gPos idx 0 0 hvac FGhost) ∨
      (sym = lfCallUnlock ∧ ccId = ccId1_0 ∧ s = unlockNoopV4Spec) ∨
      (sym = lfCallErrno ∧ ccId = ccId0_1 ∧ ∃ tp : BitVec 64, s = errnoLocationV4Spec tp) ∨
      (sym = lfCallMunmap ∧ ccId = ccId2_1 ∧
        ∃ (uPtr : BitVec 64) (len : Nat), s = munmapNoVmaV4Spec uPtr len)
    callsInd := fun _ _ _ => False
    callConvs := mallocngCallConvs
  }
  have hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id := rfl
  have hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id := rfl
  have hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc" := rfl
  have hSymLock : envCtx.symAddr lfSymMallocLock = pl.atomAddr malloc_lockAtom.id := rfl
  have hExt : Arm64ExtSound onExit ctx envCtx libcFreeStackOf .sysv := by
    intro sym ccId calleeCc sig s hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, st1, gPos, idx, hvac, FGhost, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, tp, rfl⟩ | ⟨rfl, rfl, uPtr, len, rfl⟩
    · have hCcEq : calleeCc = cc2_2 := Option.some.inj (hLk.symm.trans rfl); subst hCcEq
      have hSigEq : sig = CallSig.c 2 2 1568 .sysv := by
        rw [callConvToCallSig?_cc2_2] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_nontrivialFreeBupdV4SpecOpt (ovg := none) hpl hcode_nf hsc_ro hvac FGhost
    · have hCcEq : calleeCc = cc1_0 := Option.some.inj (hLk.symm.trans rfl); subst hCcEq
      have hSigEq : sig = CallSig.c 1 0 1632 .sysv := by
        rw [callConvToCallSig?_cc1_0] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_unlockNoopV4Spec_of_ok h_unlock
    · have hCcEq : calleeCc = cc0_1 := Option.some.inj (hLk.symm.trans rfl); subst hCcEq
      have hSigEq : sig = CallSig.c 0 1 1632 .sysv := by
        rw [callConvToCallSig?_cc0_1] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_errnoLocationV4Spec_of_ok tp (h_errno tp)
    · have hCcEq : calleeCc = cc2_1 := Option.some.inj (hLk.symm.trans rfl); subst hCcEq
      have hSigEq : sig = CallSig.c 2 1 1632 .sysv := by
        rw [callConvToCallSig?_cc2_1] at hSig; exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_munmapNoVmaV4Spec uPtr len (h_munmap (ptsToUninit uPtr len) len)
  refine libcFree_noVma_abiCallOk_of_wp hpl hcode_lf (envCtx := envCtx) rfl rfl hExt
    (fun x0 =>
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
      RODataAtomLoaded malloc_size_classesAtom pl ∗
      ⌜x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlock γ ptr req ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSepOpt none pl st 0 0 ∗
      sepList (groupSepOpt none) st.groups)
    (∃ₛ allocId : Nat, freeBlockOpenPostSepOpt none γ pl st ptr allocId req retiredIds 0 0)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro x0 ab
  refine Entails.trans
    (Q := ⌜x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepOpt none pl st 0 0 ∗
        sepList (groupSepOpt none) st.groups ∗
        allocaRes libcFreeV4Fn.allocas ab))
    (by sep_perm) ?_
  apply pure_sepConj_elim_left; rintro ⟨hx0, hptr_nz, hinv⟩
  rw [hx0]
  unfold MallocngBlock
  refine Entails.trans
    (Q := (∃ₛ allocId info,
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req⌝ ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ptsToUninit ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepOpt none pl st 0 0 ∗
        sepList (groupSepOpt none) st.groups ∗
        allocaRes libcFreeV4Fn.allocas ab))
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun info => ?_
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩
  refine Entails.trans
    (assert_pure_left (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
      (Entails.trans
        (Q := (ghostNatMapAuth γ st.allocTable ∗
            ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          (RODataAtomLoaded malloc_size_classesAtom pl ∗
            ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            ptsToUninit ptr req ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            allocMetaStateSepOpt none pl st 0 0 ∗
            sepList (groupSepOpt none) st.groups ∗
            allocaRes libcFreeV4Fn.allocas ab))
        (by sep_perm)
        (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup))) ?_
  apply pure_sepConj_elim_left; intro htbl
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, _hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off := by
    rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  have hgrp_eq : groupSepOpt none (st.groups[gPos]'hgPos) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
       groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepOpt none g) := by
    change groupSepOpt none g = _
    rw [groupSepOpt_extract_slot (ovg := none) g idx hidx, hslot_eq]; ac_rfl
  let F_tail : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗ allocaRes libcFreeV4Fn.allocas ab
  have hRet :
      (freeBlockSlotOpenPostSepOpt none γ pl st gPos idx allocId req off retiredIds 0 0 ∗
        ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗ F_tail) ⊢
      |==> (allocaRes libcFreeV4Fn.allocas ab ∗
        ∃ₛ aid : Nat, freeBlockOpenPostSepOpt none γ pl st ptr aid req retiredIds 0 0) :=
    Entails.trans
      (Q := allocaRes libcFreeV4Fn.allocas ab ∗
        freeBlockSlotOpenPostSepOpt none γ pl st gPos idx allocId req off retiredIds 0 0)
      (by dsimp only [F_tail]; sep_frame)
      (Entails.trans
        (sepConj_mono_right _ (freeBlockSlotOpenPostSepOpt_to_open hgPos hidx hsl hptr))
        (bupd_intro _))
  rw [sepList_extract (groupSepOpt none) st.groups gPos hgPos, hgrp_eq]
  unfold allocMetaStateSepOpt
  dsimp only
  -- 1. Blocks `0 -> 38` (`get_meta`, `get_stride`, IB canaries):
  refine Entails.trans (by sep_perm)
    (wp_libc_free_validate_0_to_38_opt (ovg := none) (pl := pl)
      (F := ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ErrnoOwn ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        ptsToUninit ptr req ∗
        allocaRes libcFreeV4Fn.allocas ab)
      hSymCtx hSymSc hinv hgPos hidx hsl hptr hptr_nz hptr_al ?_)
  -- 2. Blocks `38 -> 47 / 50` (vacate header + fast path, or slow path handoff):
  refine Entails.trans (by unfold allocMetaStateSepOpt; dsimp only [F_tail]; sep_perm)
    (wp_libc_free_fast_38_opt (ovg := none) (γ := γ) (pl := pl) (info := info)
      (retiredIds := retiredIds) (physB := 0) (slotsB := 0) (F := F_tail)
      hSymLibc hinv hgPos hidx hsl hptr hRet ?_)
  -- 3. Blocks `50 -> 51 -> 47 / 52 -> 47` (`nontrivial_free`, `__unlock`, conditional `munmap`):
  exact wp_libc_free_slow_50_noVma (γ := γ) (pl := pl) (info := info)
    (retiredIds := retiredIds) (F := F_tail)
    hSymLibc hSymLock hinv hgPos hidx hsl hptr
    (fun hvac => Or.inl ⟨rfl, rfl, _, _, _, hvac, _, rfl⟩)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (fun tp' => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, tp', rfl⟩)))
    (fun uPtr len => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, uPtr, len, rfl⟩)))
    hRet

/-- `vmaToken`-free `__libc_free(ptr)` (`freeBlockUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`, taking direct `unlock`/`errno`/`munmap` specs (no `vaSlots`,
    no `vmaToken`, no `oomAllowed`). -/
theorem libc_free_block_noVma_of_deps_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (h_unlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (h_errno : ∀ tp : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (h_munmap : ∀ (P : SepProp) (refund : Nat),
      AbiCallOk onExit (pl.symAddr "munmap") ctx (munmapSpec P refund))
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) ptr req 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBlockUnitSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame)
    fun ⟨hx0, hptr_nz⟩ => ?_
  conv => lhs; unfold MallocngHeapNoVma; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      (∀ ma ∈ st.metaAreas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64))
    (by sep_frame) fun ⟨hinv, hcap, hvg64⟩ => ?_
  have hopen := libc_free_block_open_noVma_of_deps_ok (γ := γ) hpl hcode_lf hcode_nf hsc_ro hnl0
    h_unlock h_errno h_munmap ptr req st retiredIds 1680 (Nat.le_refl _) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenNoVmaSpec]
    unfold allocMetaStateSepOpt; dsimp only
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenNoVmaSpec]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSepOpt
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st2 => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨_hsl, _hptr_eq, hpost, hma_eq⟩ => ?_
    have hcap' : 4096 * st2.metaAreas.length +
        (st2.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by
      have := hpost.meta_next.1
      have := hpost.phys_sum
      omega
    have hvg64' : ∀ ma ∈ st2.metaAreas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64 := by
      rw [hma_eq]; exact hvg64
    unfold allocMetaStateSepOpt MallocngHeapNoVma; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ st2)
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    exact pure_sepConj_intro_left ⟨hpost.inv, hcap', hvg64'⟩ (by sep_frame)

/-- `vmaToken`-free `__libc_free(NULL)` (`freeNullUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`. -/
theorem libc_free_null_noVma_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullUnitSpec (MallocngHeapNoVma γ pl) 1680) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := libcFreeSymAddrNoVma pl
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := mallocngCallConvs
  }
  refine libcFree_noVma_abiCallOk_of_wp hpl hcode_lf (envCtx := envCtx) rfl rfl
    (fun _ _ _ _ _ h _ _ => h.elim)
    (fun x0 => ⌜x0 = 0#64⌝ ∗ MallocngHeapNoVma γ pl)
    (MallocngHeapNoVma γ pl)
    (Nat.le_refl 1680) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro x0 ab
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro hx0
  rw [hx0]
  exact wp_libc_free_null (Entails.trans (by sep_perm) (bupd_intro _))

/-- `vmaToken`-free `free(NULL)` (`freeNullUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`. -/
theorem free_null_noVma_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullUnitSpec (MallocngHeapNoVma γ pl) 1680) :=
  free_wrap_sym_ok hpl hcode_wrap (libc_free_null_noVma_sym_ok hpl hcode_lf)

/-- `vmaToken`-free `free(ptr)` (`freeBlockUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`, taking direct `unlock`/`errno`/`munmap` specs. -/
theorem free_block_noVma_of_deps_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (h_unlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (h_errno : ∀ tp : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (h_munmap : ∀ (P : SepProp) (refund : Nat),
      AbiCallOk onExit (pl.symAddr "munmap") ctx (munmapSpec P refund))
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) ptr req 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_noVma_of_deps_sym_ok hpl hcode_lf hcode_nf hsc_ro hnl0
      h_unlock h_errno h_munmap ptr req)

/-- Unified `vmaToken`-free `__libc_free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `MallocngBlock γ`, taking direct `unlock`/`errno`/`munmap` specs. -/
theorem libc_free_noVma_unit_of_deps_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (h_unlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (h_errno : ∀ tp : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (h_munmap : ∀ (P : SepProp) (refund : Nat),
      AbiCallOk onExit (pl.symAddr "munmap") ctx (munmapSpec P refund)) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeUnitSpec]
  have hpre_or :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        (MallocngHeapNoVma γ pl ∗
          (⌜rb0.x0 = 0#64⌝ ∨ₛ
            (∃ₛ req, ⌜rb0.x0 ≠ 0#64⌝ ∗ ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req)))) ⊢
      ((⌜rb0.x0 = 0#64⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapNoVma γ pl)) ∨ₛ
        ((∃ₛ req, ⌜rb0.x0 ≠ 0#64⌝ ∗ ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapNoVma γ pl))) := by
    rw [← sepOr_sepConj_left]
    sep_perm
  refine Reaches.mono_pre hpre_or (Reaches.or_left ?_ ?_)
  · refine Reaches.assert_pure (φ := rb0.x0 = 0#64) (by sep_frame) fun hx0 => ?_
    have hnull := libc_free_null_noVma_sym_ok (onExit := onExit) (γ := γ) hpl hcode_lf
      rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hnull
    dsimp only [freeNullUnitSpec]; sep_frame
  · simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun req => ?_
    refine Reaches.assert_pure (φ := rb0.x0 ≠ 0#64) (by sep_frame) fun hne => ?_
    have hblk := libc_free_block_noVma_of_deps_sym_ok (onExit := onExit) (γ := γ)
      hpl hcode_lf hcode_nf hsc_ro hnl0 h_unlock h_errno h_munmap rb0.x0 req
      rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hblk
    dsimp only [freeBlockUnitSpec]
    have hp : rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64 := ⟨rfl, hne⟩
    sep_frame

/-- Unified `vmaToken`-free `free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `MallocngBlock γ`, taking direct `unlock`/`errno`/`munmap` specs. -/
theorem free_noVma_unit_of_deps_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (h_unlock : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full))
    (h_errno : ∀ tp : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (h_munmap : ∀ (P : SepProp) (refund : Nat),
      AbiCallOk onExit (pl.symAddr "munmap") ctx (munmapSpec P refund)) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_noVma_unit_of_deps_sym_ok hpl hcode_lf hcode_nf hsc_ro hnl0
      h_unlock h_errno h_munmap)

/-- Lift any `freeUnitSpec` over `MallocngBlock γ` to `unboundedOomBlock (MallocngBlock γ) maxReq`. -/
theorem freeUnitSpec_unbounded_of_base {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx heap : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {maxReq stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (freeUnitSpec heap block stackNeed)) :
    AbiCallOk onExit entry ctx
      (freeUnitSpec heap (unboundedOomBlock block maxReq) stackNeed) := by
  refine AbiCallOk.conseq (spec := freeUnitSpec heap block stackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hok
  intro rb
  dsimp only [freeUnitSpec]
  refine sepConj_mono_right heap ?_
  refine sepOr_elim (sepOr_intro_left _ _) (Entails.trans ?_ (sepOr_intro_right _ _))
  refine sepExists_mono fun req => ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  exact unboundedOomBlock_to_base block maxReq rb.x0 req

/-- Lift any `freeBlockUnitSpec` over `MallocngBlock γ` to
    `unboundedOomBlock (MallocngBlock γ) maxReq`. -/
theorem freeBlockUnitSpec_unbounded_of_base {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx heap : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {req maxReq stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (freeBlockUnitSpec heap block ptr req stackNeed)) :
    AbiCallOk onExit entry ctx
      (freeBlockUnitSpec heap (unboundedOomBlock block maxReq) ptr req stackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockUnitSpec heap block ptr req stackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hok
  intro rb
  dsimp only [freeBlockUnitSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact unboundedOomBlock_to_base block maxReq ptr req

/-- `vmaToken`-free `__libc_free(ptr)` (`freeBlockUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`, instantiated from any `MallocngCoreDepsIfaceAt vg onExit pl`. -/
theorem libc_free_block_noVma_core_sym_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) ptr req 1680) :=
  libc_free_block_noVma_of_deps_sym_ok hpl hcode_lf hcode_nf hsc_ro hnl0
    (AbiCallOk.mono_ctx hdeps_ctx (deps.unlock_ok .full))
    (fun tp => AbiCallOk.mono_ctx hdeps_ctx (deps.errno_location_ok tp))
    (fun P refund => AbiCallOk.mono_ctx hdeps_ctx (deps.munmap_ok P refund))
    ptr req

/-- `vmaToken`-free `__libc_free(ptr)` (`freeBlockUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`. -/
theorem libc_free_block_noVma_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) ptr req 1680) :=
  libc_free_block_noVma_core_sym_ok (vg := .gib64) hpl deps.toAtGib64.toCore
    hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req

/-- `vmaToken`-free `free(ptr)` (`freeBlockUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl`. -/
theorem free_block_noVma_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) ptr req 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_noVma_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req)

/-- Unified `vmaToken`-free `__libc_free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `MallocngBlock γ`. -/
theorem libc_free_noVma_unit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) 1680) :=
  libc_free_noVma_unit_of_deps_sym_ok hpl hcode_lf hcode_nf hsc_ro hnl0
    (AbiCallOk.mono_ctx hdeps_ctx (deps.unlock_ok .full))
    (fun tp => AbiCallOk.mono_ctx hdeps_ctx (deps.errno_location_ok tp))
    (fun P refund => AbiCallOk.mono_ctx hdeps_ctx (deps.munmap_ok P refund))

/-- Unified `vmaToken`-free `free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `MallocngBlock γ`. -/
theorem free_noVma_unit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (MallocngBlock γ) 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_noVma_unit_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx)

/-- Unified `vmaToken`-free `__libc_free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `unboundedOomBlock (MallocngBlock γ) maxReq`. -/
theorem libc_free_noVma_unit_unbounded_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (maxReq : Nat := 2 ^ 62) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (unboundedOomBlock (MallocngBlock γ) maxReq) 1680) :=
  freeUnitSpec_unbounded_of_base
    (libc_free_noVma_unit_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx)

/-- Unified `vmaToken`-free `free(p)` (`freeUnitSpec`, `stackNeed := 1680`) over
    `MallocngHeapNoVma γ pl` and `unboundedOomBlock (MallocngBlock γ) maxReq`. -/
theorem free_noVma_unit_unbounded_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (maxReq : Nat := 2 ^ 62) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeUnitSpec (MallocngHeapNoVma γ pl) (unboundedOomBlock (MallocngBlock γ) maxReq) 1680) :=
  freeUnitSpec_unbounded_of_base
    (free_noVma_unit_sym_ok hpl deps hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx)

/-! ## 3. Exact-Heap Ground Bridge (`GroundHoldsAtOom ↔ GroundHoldsAt`) -/

end

private theorem sepList_mono_noVma {α : Type} {f g : α → SepProp}
    (hfg : ∀ x, f x ⊢ g x) : ∀ xs : List α, sepList f xs ⊢ sepList g xs
  | [] => Entails.rfl
  | x :: xs => sepConj_mono (hfg x) (sepList_mono_noVma hfg xs)

private theorem metaAreaSep_to_noVma (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    metaAreaSep secret ma ⊢ metaAreaSepOpt false secret ma := by
  unfold metaAreaSep metaAreaSepOpt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  sep_frame

private theorem groupSep_to_noVma (g : Pure.GroupDesc) :
    groupSep g ⊢ groupSepOpt none g := by
  unfold groupSep groupSepOpt optVmaToken
  dsimp only
  by_cases h : 0 < g.mapPages <;> simp only [h, ↓reduceIte] <;> sep_frame

private theorem metaAreaSepOpt_false_with_vaSlots2 (secret : BitVec 64) (ma : Pure.MetaAreaDesc)
    (hfrom : ma.fromMmap = true) (hvg : metaAreaVg ma.vgTag = .gib64) :
    (vaSlots 2 ∗ metaAreaSepOpt false secret ma) ⊢ metaAreaSep secret ma := by
  unfold metaAreaSepOpt metaAreaSep
  simp only [Bool.false_and, Bool.false_eq_true, hfrom, hvg, ↓reduceIte]
  rw [← vaSlotsAt_gib64]
  sep_perm

private theorem metaAreaSepOpt_false_eq_of_not_mmap (secret : BitVec 64) (ma : Pure.MetaAreaDesc)
    (hfrom : ma.fromMmap = false) :
    metaAreaSepOpt false secret ma = metaAreaSep secret ma := by
  unfold metaAreaSepOpt metaAreaSep
  simp only [Bool.false_and, Bool.false_eq_true, hfrom, ↓reduceIte]

private theorem groupSepOpt_none_with_vmaToken (g : Pure.GroupDesc) (hmp : 0 < g.mapPages) :
    (vmaToken g.groupAddr (g.mapPages * 4096) ∗ groupSepOpt none g) ⊢ groupSep g := by
  unfold groupSepOpt groupSep optVmaToken
  dsimp only
  simp only [hmp, ↓reduceIte]
  sep_perm

private theorem groupSepOpt_none_eq_of_not_mmap (g : Pure.GroupDesc) (hmp : ¬ 0 < g.mapPages) :
    groupSepOpt none g = groupSep g := by
  unfold groupSepOpt groupSep optVmaToken
  dsimp only
  simp only [hmp, ↓reduceIte]

private theorem restore_metaAreas_oom {s : State} {h : GroundHeap}
    {secret : BitVec 64} {P : SepProp} :
    ∀ (mas : List Pure.MetaAreaDesc),
      (∀ ma ∈ mas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64) →
      GroundHoldsAtOom s h (vaSlots 1 ∗ sepList (metaAreaSepOpt false secret) mas ∗ P) →
      GroundHoldsAtOom s h (vaSlots 1 ∗ sepList (metaAreaSep secret) mas ∗ P)
  | [], _, hp => hp
  | ma :: tl, hvg64, hp => by
    have htl : ∀ m ∈ tl, m.fromMmap = true → metaAreaVg m.vgTag = .gib64 :=
      fun m hm => hvg64 m (List.mem_cons_of_mem ma hm)
    cases hfrom : ma.fromMmap with
    | false =>
      have heq := metaAreaSepOpt_false_eq_of_not_mmap secret ma hfrom
      have hp1 : GroundHoldsAtOom s h
          (vaSlots 1 ∗ sepList (metaAreaSepOpt false secret) tl ∗ (metaAreaSep secret ma ∗ P)) :=
        hp.entails (by dsimp only [sepList]; rw [heq]; sep_perm)
      have hp2 := restore_metaAreas_oom (P := metaAreaSep secret ma ∗ P) tl htl hp1
      exact hp2.entails (by dsimp only [sepList]; sep_perm)
    | true =>
      have hvg : metaAreaVg ma.vgTag = .gib64 := hvg64 ma List.mem_cons_self hfrom
      have hmint := GroundHoldsAtOom.mint_vaSlots 2 hp
      have hp1 : GroundHoldsAtOom s h
          (vaSlots 1 ∗ sepList (metaAreaSepOpt false secret) tl ∗ (metaAreaSep secret ma ∗ P)) :=
        hmint.entails (Entails.trans
          (Q := vaSlots 1 ∗ sepList (metaAreaSepOpt false secret) tl ∗
            ((vaSlots 2 ∗ metaAreaSepOpt false secret ma) ∗ P))
          (by dsimp only [sepList]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left P (metaAreaSepOpt_false_with_vaSlots2 secret ma hfrom hvg)))))
      have hp2 := restore_metaAreas_oom (P := metaAreaSep secret ma ∗ P) tl htl hp1
      exact hp2.entails (by dsimp only [sepList]; sep_perm)

private theorem restore_groups_oom {s : State} {h : GroundHeap} {P : SepProp} :
    ∀ (gs : List Pure.GroupDesc),
      GroundHoldsAtOom s h (vaSlots 1 ∗ sepList (groupSepOpt none) gs ∗ P) →
      GroundHoldsAtOom s h (vaSlots 1 ∗ sepList groupSep gs ∗ P)
  | [], hp => hp
  | g :: tl, hp => by
    by_cases hmp : 0 < g.mapPages
    · have hmint := GroundHoldsAtOom.mint_vmaToken g.groupAddr (g.mapPages * 4096) hp
      have hp1 : GroundHoldsAtOom s h
          (vaSlots 1 ∗ sepList (groupSepOpt none) tl ∗ (groupSep g ∗ P)) :=
        hmint.entails (Entails.trans
          (Q := vaSlots 1 ∗ sepList (groupSepOpt none) tl ∗
            ((vmaToken g.groupAddr (g.mapPages * 4096) ∗ groupSepOpt none g) ∗ P))
          (by dsimp only [sepList]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left P (groupSepOpt_none_with_vmaToken g hmp)))))
      have hp2 := restore_groups_oom (P := groupSep g ∗ P) tl hp1
      exact hp2.entails (by dsimp only [sepList]; sep_perm)
    · have heq := groupSepOpt_none_eq_of_not_mmap g hmp
      have hp1 : GroundHoldsAtOom s h
          (vaSlots 1 ∗ sepList (groupSepOpt none) tl ∗ (groupSep g ∗ P)) :=
        hp.entails (by dsimp only [sepList]; rw [heq]; sep_perm)
      have hp2 := restore_groups_oom (P := groupSep g ∗ P) tl hp1
      exact hp2.entails (by dsimp only [sepList]; sep_perm)

public section

/-- Exact equality relating `unboundedOomHeap m` (for any `MallocngIface` whose `HeapCore` is
    `MallocngHeapCore γ pl`) to `oomAllowed ∗ ∃ₛ pa sa, ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa`. -/
theorem unboundedOomHeap_eq_oom_mallocngHeap
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    {γ : GName} (m : MallocngIface onExit pl maxSingleReq)
    (hCore : m.HeapCore = MallocngHeapCore γ pl) :
    unboundedOomHeap m = (oomAllowed ∗ ∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) := by
  unfold unboundedOomHeap unboundedOomHeapCore
  rw [hCore]
  simp only [MallocngHeap_eq_errno_sep]
  rw [sepConj_comm ErrnoOwn, sepConj_assoc]
  congr 1
  rw [sepExists_sepConj_left]
  congr 1; funext pa
  rw [sepExists_sepConj_left]
  congr 1; funext sa
  ac_rfl

/-- Exact-heap forward bridge (`GroundHoldsAtOom → GroundHoldsAt`): drops `oomAllowed`, `physMem`,
    `vaSlots`, and `vmaToken` from the unbounded OOM heap while proving via
    `GroundHoldsAtOom.vaSlots_granularity_eq` that every `mmap`-backed `meta_area` uses `.gib64`,
    and transports into strict `GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R)` on the **exact
    same** `GroundHeap` `h`. -/
theorem unboundedOomHeap_to_noVma_holdsAt {s : State} {h : GroundHeap}
    {γ : GName} {pl : LinkPlacement} {R : SepProp} [SepNoOom R]
    (hp : GroundHoldsAtOom s h
      ((oomAllowed ∗ ∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ R)) :
    GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R) := by
  have hp_ex : GroundHoldsAtOom s h
      (∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ oomAllowed ∗ MallocngHeap γ pl pa sa ∗ R) :=
    hp.entails (by
      refine Entails.trans (by sep_perm :
          (oomAllowed ∗ ∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ R ⊢
          (∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ (oomAllowed ∗ R)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun pa => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun sa => ?_
      sep_perm)
  obtain ⟨pa, hp_pa⟩ := GroundHoldsAtOom.exists_elim hp_ex
  obtain ⟨sa, hp_sa⟩ := GroundHoldsAtOom.exists_elim hp_pa
  obtain ⟨hsa, hp_mng⟩ := GroundHoldsAtOom.pure_sep_elim hp_sa
  have hp_st_ex : GroundHoldsAtOom s h
      (∃ₛ (st : Pure.MallocngState) (pe se : Nat) (retiredIds : List Nat),
        ⌜Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length +
            (st.groups.map Pure.GroupDesc.physBytes).sum +
            pa + pe ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
        oomAllowed ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList groupSep st.groups ∗
        physMem (pa + pe) ∗
        vaSlots (sa + se) ∗
        R) :=
    hp_mng.entails (by
      unfold MallocngHeap
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_mono fun st => sepExists_mono fun pe =>
        sepExists_mono fun se => sepExists_mono fun retiredIds => ?_
      sep_perm)
  obtain ⟨st, hp1⟩ := GroundHoldsAtOom.exists_elim hp_st_ex
  obtain ⟨pe, hp2⟩ := GroundHoldsAtOom.exists_elim hp1
  obtain ⟨se, hp3⟩ := GroundHoldsAtOom.exists_elim hp2
  obtain ⟨retiredIds, hp4⟩ := GroundHoldsAtOom.exists_elim hp3
  obtain ⟨⟨hinv, hcap⟩, hp5⟩ := GroundHoldsAtOom.pure_sep_elim hp4
  have hvg64 : ∀ ma ∈ st.metaAreas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64 := by
    intro ma hma_mem hfrom
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hma_mem
    have hp_pair : GroundHoldsAtOom s h
        (vaSlotsAt (metaAreaVg (st.metaAreas[i]'hi).vgTag) 2 ∗
          vaSlotsAt .gib64 (sa + se) ∗
          emp) :=
      hp5.entails (by
        rw [sepList_extract (metaAreaSep st.secret) st.metaAreas i hi]
        unfold metaAreaSep
        simp only [hfrom, ↓reduceIte]
        rw [← vaSlotsAt_gib64]
        sep_frame)
    exact GroundHoldsAtOom.vaSlots_granularity_eq (by omega) (by omega) hp_pair
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  have hp_oom_noVma : GroundHoldsAtOom s h (MallocngHeapNoVma γ pl ∗ R) :=
    hp5.entails (by
      unfold MallocngHeapNoVma
      rw [sepExists_sepConj_left]
      refine Entails.trans ?_ (sepExists_intro _ st)
      rw [sepExists_sepConj_left]
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      rw [sepConj_assoc]
      refine pure_sepConj_intro_left ⟨hinv, hcap', hvg64⟩ ?_
      refine Entails.trans
        (Q := (sepList (metaAreaSep st.secret) st.metaAreas ∗ sepList groupSep st.groups) ∗
          (ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗
            ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            R))
        (by sep_frame) ?_
      refine Entails.trans
        (sepConj_mono_left _ (sepConj_mono
          (sepList_mono_noVma (metaAreaSep_to_noVma st.secret) st.metaAreas)
          (sepList_mono_noVma groupSep_to_noVma st.groups))) ?_
      sep_perm)
  exact GroundHoldsAtOom.to_strict_of_noOom hp_oom_noVma

/-- Exact-heap reverse bridge (`GroundHoldsAt → GroundHoldsAtOom`): lifts `MallocngHeapNoVma γ pl ∗ R`
    into OOM mode with `oomAllowed ∗ vaSlots 1`, mints `physMem 0`, per-`meta_area` `vaSlots 2`,
    and per-`mmap`-group `vmaToken` tokens on the **exact same** `GroundHeap` `h`, and repacks
    `(oomAllowed ∗ ∃ₛ pa sa, ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ R`. -/
theorem noVma_to_unboundedOomHeap_holdsAtOom {s : State} {h : GroundHeap}
    {γ : GName} {pl : LinkPlacement} {R : SepProp} [SepNoOom R]
    (hp : GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R)) :
    GroundHoldsAtOom s h
      ((oomAllowed ∗ ∃ₛ (pa sa : Nat), ⌜1 ≤ sa⌝ ∗ MallocngHeap γ pl pa sa) ∗ R) := by
  have hp_oom : GroundHoldsAtOom s h (oomAllowed ∗ vaSlots 1 ∗ MallocngHeapNoVma γ pl ∗ R) :=
    GroundHoldsAt.to_oom_with_oomAllowed_vaSlots1 hp
  have hp_ex : GroundHoldsAtOom s h
      (∃ₛ (st : Pure.MallocngState) (retiredIds : List Nat),
        ⌜Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length +
            (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT ∧
          (∀ ma ∈ st.metaAreas, ma.fromMmap = true → metaAreaVg ma.vgTag = .gib64)⌝ ∗
        oomAllowed ∗
        vaSlots 1 ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSepOpt false st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList (groupSepOpt none) st.groups ∗
        R) :=
    hp_oom.entails (by
      unfold MallocngHeapNoVma
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_mono fun st => sepExists_mono fun retiredIds => ?_
      sep_perm)
  obtain ⟨st, hp1⟩ := GroundHoldsAtOom.exists_elim hp_ex
  obtain ⟨retiredIds, hp2⟩ := GroundHoldsAtOom.exists_elim hp1
  obtain ⟨⟨hinv, hcap, hvg64⟩, hp3⟩ := GroundHoldsAtOom.pure_sep_elim hp2
  have hp4 := GroundHoldsAtOom.mint_physMem 0 hp3
  have hp_ma0 : GroundHoldsAtOom s h
      (vaSlots 1 ∗ sepList (metaAreaSepOpt false st.secret) st.metaAreas ∗
        (physMem 0 ∗ oomAllowed ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗
          ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepOpt none) st.groups ∗
          R)) :=
    hp4.entails (by sep_perm)
  have hp_ma1 := restore_metaAreas_oom st.metaAreas hvg64 hp_ma0
  have hp_gr0 : GroundHoldsAtOom s h
      (vaSlots 1 ∗ sepList (groupSepOpt none) st.groups ∗
        (physMem 0 ∗ oomAllowed ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗
          ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          R)) :=
    hp_ma1.entails (by sep_perm)
  have hp_gr1 := restore_groups_oom st.groups hp_gr0
  exact hp_gr1.entails (by
    refine Entails.trans
      (Q := (oomAllowed ∗
          (ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗
            ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            sepList groupSep st.groups ∗
            physMem (0 + 0) ∗
            vaSlots (1 + 0))) ∗ R)
      (by simp only [Nat.add_zero]; sep_perm) ?_
    refine sepConj_mono_left R (sepConj_mono_right oomAllowed ?_)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 1)
    refine pure_sepConj_intro_left (Nat.le_refl 1) ?_
    unfold MallocngHeap
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    exact pure_sepConj_intro_left ⟨hinv, by omega⟩ Entails.rfl)

/-- Convenience forward bridge directly taking `unboundedOomHeap m ∗ R` for any `MallocngIface`
    whose `HeapCore` is `MallocngHeapCore γ pl`. -/
theorem unboundedOomHeap_iface_to_noVma_holdsAt {s : State} {h : GroundHeap}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    {γ : GName} (m : MallocngIface onExit pl maxSingleReq)
    (hCore : m.HeapCore = MallocngHeapCore γ pl)
    {R : SepProp} [SepNoOom R]
    (hp : GroundHoldsAtOom s h (unboundedOomHeap m ∗ R)) :
    GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R) := by
  rw [unboundedOomHeap_eq_oom_mallocngHeap m hCore] at hp
  exact unboundedOomHeap_to_noVma_holdsAt hp

/-- Convenience reverse bridge directly producing `unboundedOomHeap m ∗ R` for any `MallocngIface`
    whose `HeapCore` is `MallocngHeapCore γ pl`. -/
theorem noVma_to_unboundedOomHeap_iface_holdsAtOom {s : State} {h : GroundHeap}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    {γ : GName} (m : MallocngIface onExit pl maxSingleReq)
    (hCore : m.HeapCore = MallocngHeapCore γ pl)
    {R : SepProp} [SepNoOom R]
    (hp : GroundHoldsAt s h (MallocngHeapNoVma γ pl ∗ R)) :
    GroundHoldsAtOom s h (unboundedOomHeap m ∗ R) := by
  rw [unboundedOomHeap_eq_oom_mallocngHeap m hCore]
  exact noVma_to_unboundedOomHeap_holdsAtOom hp

end

end VerifiedLibraries.Mallocng
