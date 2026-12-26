/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallDefsCore
public import ProofLib.X86.Logic.SepProp
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool
public import VerifiedLibraries.MallocngX86.Proofs.Spec
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 `mallocng` Heap, Meta, & Group Representation Invariants (`VerifiedLibraries.MallocngX86.Proofs.HeapInv`)

Defines the concrete `X86.SepProp` spatial layout predicates for musl 1.2.5's `mallocng` allocator
on Linux x86-64 while reusing all ISA-agnostic pure models (`VerifiedLibraries.Mallocng.Pure.*`)
verbatim:
1. `.rodata` byte-table equalities against `MallocngX86Atoms` (`malloc_size_classes`, `debruijn32`,
   `med_cnt_tab`, `small_cnt_tab`);
2. `sepList` separating conjunction over lists with index focus/update laws;
3. Concrete LP64 spatial predicates `MetaSlot` (`40` B), `FreeMetaNode` (`40` B), `MetaAreaAt`
   (`4096` B), `SlotAt` (in-band header/footer keeping live caller payload `[p, p + req)` strictly
   disjoint from heap ownership), `GroupAt` (`struct group`), and `AllocCtx` (`928` B
   `__malloc_context`);
4. `X86VaBounds` (`X86_USER_VA_LIMIT = 0x7ffffffff000`), `X86VmResources` / `VaSlots` / `SlabPool`
   physical & VMA-slot pool conservation, and `MallocngHeapInv` with downward budget monotonicity
   and non-vacuity.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86

open AsmCore (PAGE_SIZE)
open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. `.rodata` Table Byte Equalities Against `VerifiedLibraries.Mallocng.Pure` -/

theorem malloc_size_classesAtom_bytes_eq :
    malloc_size_classesAtom.bytes = Pure.sizeClassBytes := by decide

theorem debruijn32_3108Atom_bytes_eq :
    debruijn32_3108Atom.bytes = Pure.debruijn32Bytes := by decide

theorem debruijn32_3475Atom_bytes_eq :
    debruijn32_3475Atom.bytes = Pure.debruijn32Bytes := by decide

theorem med_cnt_tabAtom_bytes_eq :
    med_cnt_tabAtom.bytes = Pure.medCntTabBytes := by decide

theorem small_cnt_tabAtom_bytes_eq :
    small_cnt_tabAtom.bytes = Pure.smallCntTabBytes := by decide

/-! ## 2. List Separating Conjunction (`sepList`) & VM Resource Bundle -/

/-- Separating conjunction over a list of elements (`sepList f [] = X86.emp`). -/
@[expose] def sepList {α : Type} (f : α → X86.SepProp) : List α → X86.SepProp
  | [] => X86.emp
  | x :: xs => f x ∗ sepList f xs

@[simp] theorem sepList_nil {α : Type} (f : α → X86.SepProp) : sepList f [] = X86.emp := rfl

@[simp] theorem sepList_cons {α : Type} (f : α → X86.SepProp) (x : α) (xs : List α) :
    sepList f (x :: xs) = (f x ∗ sepList f xs) := rfl

theorem sepList_append {α : Type} (f : α → X86.SepProp) (xs ys : List α) :
    sepList f (xs ++ ys) = (sepList f xs ∗ sepList f ys) := by
  induction xs with
  | nil => simp [X86.emp_sepConj]
  | cons x xs ih => simp [ih, X86.sepConj_assoc]

theorem sepList_extract {α : Type} (f : α → X86.SepProp) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    sepList f xs = (f (xs[i]'hi) ∗ sepList f (xs.take i ++ xs.drop (i + 1))) := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [sepList_cons, List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih i hi']
      sep_perm

theorem sepList_set {α : Type} (f : α → X86.SepProp) (xs : List α) (i : Nat)
    (hi : i < xs.length) (v : α) :
    (f v ∗ sepList f (xs.take i ++ xs.drop (i + 1))) = sepList f (xs.set i v) := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, sepList_cons,
        List.set_cons_succ]
      rw [← ih i hi']
      sep_perm

/-- Virtual-memory and physical-budget spatial resources over `X86.SepProp`
    (instantiated directly by `X86.anonRange`, `X86.vmaTokenAt`, `X86.physMem`, and
    `X86.vaSlotsAt` from `ProofLib.X86.Logic.Core`). -/
structure X86VmResources where
  anonRange : BitVec 64 → Nat → X86.SepProp
  vmaTokenAt : VaGranularity → BitVec 64 → Nat → X86.SepProp
  physMem : Nat → X86.SepProp
  vaSlotsAt : VaGranularity → Nat → X86.SepProp
  physMem_add : ∀ m n : Nat, physMem (m + n) = (physMem m ∗ physMem n)
  vaSlotsAt_add : ∀ (g : VaGranularity) (m n : Nat),
    vaSlotsAt g (m + n) = (vaSlotsAt g m ∗ vaSlotsAt g n)

/-! ## 3. Concrete LP64 Spatial Predicates (`MetaSlot`, `FreeMetaNode`, `MetaAreaAt`) -/

/-- Exact 40-byte `struct meta` spatial ownership at `g.metaAddr`:
    - `+0x00` `prev` (`u64`), `+0x08` `next` (`u64`), `+0x10` `mem` (`u64`, pointing to `g.groupAddr`),
    - `+0x18` `avail_mask` (`u32`), `+0x1c` `freed_mask` (`u32`),
    - `+0x20` packed bitfield `last_idx | freeable | sizeclass | maplen` (`u64`). -/
@[expose] def MetaSlot (g : Pure.GroupDesc) : X86.SepProp :=
  X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
  X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
  X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
  X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
  X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
  X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)

/-- 40-byte `struct meta` node residing on the `ctx.free_meta_head` circular doubly-linked ring:
    owns `prev` (`+0x00`), `next` (`+0x08`), and uninitialized body `[+0x10 .. +0x28)`. -/
@[expose] def FreeMetaNode (addr prev next : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (addr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full prev ∗
  X86.ptsToU64 (addr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full next ∗
  X86.ptsToUninit (addr + BitVec.ofNat 64 Pure.META_OFF_MEM) 24

/-- 4096-byte `struct meta_area` page at `a.base` under VA granularity `vg`:
    - `+0x00` `check = secret` (`u64`), `+0x08` `next = a.next` (`u64`),
    - `+0x10` `nslots = 101` (`u32`), `+0x14` 4-byte alignment padding,
    - uncarved `avail_meta` slots `[24 + 40 * a.carvedSlots .. 24 + 40 * 101)`,
    - 32-byte trailing page padding `[4064 .. 4096)`. -/
@[expose] def MetaAreaAt (_vm : X86VmResources) (_vg : VaGranularity) (secret : BitVec 64)
    (a : Pure.MetaAreaDesc) : X86.SepProp :=
  X86.ptsToU64 a.base .full secret ∗
  (if a.next == 0#64 then X86.ptsToUninit (a.base + 8#64) 8 else X86.ptsToU64 (a.base + 8#64) .full a.next) ∗
  X86.ptsToU32 (a.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
  X86.ptsToUninit (a.base + 20#64) 4 ∗
  X86.ptsToUninit
    (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * a.carvedSlots))
    (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - a.carvedSlots)) ∗
  X86.ptsToUninit
    (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
    Pure.META_AREA_TAIL_BYTES

/-! ## 4. Per-Slot & Group Spatial Layout (`SlotAt`, `GroupAt`) -/

/-- Spatial ownership of the IB prefix `[slot - 4, slot + 16 * offUnits)` of an active `userAlloc`
    slot (`offset16 = idx * (stride / 16) + offUnits`; `[slot - 4]` is always `0#8`). -/
@[expose] def activeSlotPrefixSep (slot : BitVec 64) (idx remSlack baseOffUnits offUnits : Nat) :
    X86.SepProp :=
  let p := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits)
  let offset16 := baseOffUnits + offUnits
  if offUnits == 0 then
    X86.ptsTo (slot - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16)
  else
    X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
    X86.ptsToUninit slot (Pure.UNIT * offUnits - 4) ∗
    X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16)

/-- Spatial ownership of the IB prefix `[slot - 4, slot + 16 * offUnits)` of an active `nestedGroup`
    slot (`p[-3] = (idx % 32) | 0xc0`). -/
@[expose] def nestedSlotPrefixSep (slot : BitVec 64) (idx baseOffUnits offUnits : Nat) :
    X86.SepProp :=
  let p := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits)
  let offset16 := baseOffUnits + offUnits
  let nestedHdr :=
    [0#8, (BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offset16)
  if offUnits == 0 then
    X86.ptsTo (slot - 4#64) .full nestedHdr
  else
    X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
    X86.ptsToUninit slot (Pure.UNIT * offUnits - 4) ∗
    X86.ptsTo (p - 4#64) .full nestedHdr

/-- Spatial ownership of the IB suffix `[payloadEnd, slotEnd)` (`remSlack = slotEnd - payloadEnd`
    bytes) of an active slot, keeping `[payloadEnd] = 0#8` and `[slotEnd - 5 .. slotEnd)`
    non-overlapping for all `remSlack` (including `remSlack = 5`). -/
@[expose] def activeSlotSuffixSep (payloadEnd slotEnd : BitVec 64) (remSlack : Nat) :
    X86.SepProp :=
  if remSlack == 0 then
    X86.emp
  else if remSlack ≤ 4 then
    X86.ptsToU8 payloadEnd .full 0#8 ∗
    X86.ptsToUninit (payloadEnd + 1#64) (remSlack - 1)
  else if remSlack == 5 then
    X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
  else
    X86.ptsToU8 payloadEnd .full 0#8 ∗
    X86.ptsToUninit (payloadEnd + 1#64) (remSlack - 6) ∗
    X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))

/-- Exact in-band header/footer ownership of slot `idx` (`[slot - 4, slot + stride - 4)`)
    within group `g`:
    - `.free hdr3`: `[slot - 4] = 0#8`, `[slot - 3 .. slot)` optional 3-byte header, and
      `[slot .. slot + stride - 4)` uninitialized;
    - `.userAlloc _ req offUnits`: owns `activeSlotPrefixSep` (`[slot - 4 .. p)`) and
      `activeSlotSuffixSep` (`[p + req .. slotEnd)`), while leaving the live caller payload
      `[p .. p + req)` **completely disjoint** from heap ownership;
    - `.nestedGroup _ parentReq offUnits`: owns `nestedSlotPrefixSep` and `activeSlotSuffixSep`
      around the nested `struct group` payload `[p .. p + parentReq)`. -/
@[expose] def SlotAt (g : Pure.GroupDesc) (idx : Nat) (st : Pure.SlotStatus) : X86.SepProp :=
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let stride := g.stride
  let baseOffUnits := idx * (stride / 16)
  match st with
  | .free none =>
    X86.ptsToU8 (slot - 4#64) .full 0#8 ∗
    X86.ptsToUninit (slot - 3#64) (stride - 1)
  | .free (some (b3, off16)) =>
    X86.ptsTo (slot - 4#64) .full ([0#8, b3] ++ AsmCore.leBytes16 off16) ∗
    X86.ptsToUninit slot (stride - 4)
  | .userAlloc _ req offUnits =>
    let remSlack := (stride - Pure.IB) - (Pure.UNIT * offUnits + req)
    let pEnd := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits + req)
    activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits ∗
    activeSlotSuffixSep pEnd slotEnd remSlack
  | .nestedGroup _ parentReq offUnits =>
    let remSlack := (stride - Pure.IB) - (Pure.UNIT * offUnits + parentReq)
    let pEnd := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits + parentReq)
    nestedSlotPrefixSep slot idx baseOffUnits offUnits ∗
    activeSlotSuffixSep pEnd slotEnd remSlack

/-- Spatial ownership of `g->active_idx` (`[g.groupAddr + 8]`): exact byte `BitVec.ofNat 8 g.activeIdx`
    for zero-mapped `mmap` groups (`0 < g.mapPages`), and a 5-bit bitfield byte
    (`b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)`) for nested groups (`g.mapPages = 0`)
    whose upper 3 padding bits come from an uninitialized parent slot and are preserved across RMW. -/
@[expose] def GroupActiveIdxAt (g : Pure.GroupDesc) : X86.SepProp :=
  if 0 < g.mapPages then
    X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx)
  else
    ∃ₛ b : BitVec 8, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
      X86.ptsToU8 (g.groupAddr + 8#64) .full b

/-- Concrete spatial ownership of a `struct group` at `g.groupAddr` under VA granularity `vg`:
    - `+0x00` `meta` (`u64` pointing to `g.metaAddr`),
    - `+0x08` `active_idx` (`u8`, 5-bit bitfield via `GroupActiveIdxAt`) + 3-byte pad `[+0x09 .. +0x0c)`,
    - per-slot ownership `sepList` across `g.slots.zipIdx` (`[+0x0c .. +0x0c + cnt * stride)`),
    - trailing `0#8` end-canary byte at `g.slotEndAddr g.lastIdx` (`slotEnd`),
    - remaining page padding up to `g.mapPages * 4096` together with `anonRange` and
      `vmaTokenAt vg` when `0 < g.mapPages`. -/
@[expose] def GroupAt (vm : X86VmResources) (vg : VaGranularity) (g : Pure.GroupDesc) :
    X86.SepProp :=
  let endCanaryAddr := g.slotEndAddr g.lastIdx
  let usedBytes := 13 + (g.lastIdx + 1) * g.stride
  X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
  GroupActiveIdxAt g ∗
  X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.physBytes - usedBytes) ∗
    vm.anonRange g.groupAddr g.physBytes ∗
    vm.vmaTokenAt vg g.groupAddr g.physBytes
   else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.nestedBytes - usedBytes)
   else X86.emp)

/-! ## 5. Global Context (`AllocCtx`), VA Bounds, `VaSlots`, `SlabPool`, & `MallocngHeapInv` -/

/-- Head pointer (`0#64` when empty) of active size-class ring `sc` in `st`. -/
@[expose] def activeRingHead (st : Pure.MallocngState) (sc : Nat) : BitVec 64 :=
  match (st.activeRings.getD sc []).head? with
  | none => 0#64
  | some gid =>
    match st.groups.find? (fun g => g.groupId == gid) with
    | some g => g.metaAddr
    | none => 0#64

/-- Head pointer (`0#64` when empty) of `ctx.free_meta_head`. -/
@[expose] def freeMetaHead (st : Pure.MallocngState) : BitVec 64 :=
  st.freeMetaRing.headD 0#64

/-- Spatial ownership of a contiguous array of `u64` entries starting at `base`. -/
@[expose] def u64ArrayAt (base : BitVec 64) (vals : List (BitVec 64)) : X86.SepProp :=
  sepList (fun (p : BitVec 64 × Nat) =>
    X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1) vals.zipIdx

/-- Exact 928-byte spatial ownership of `struct malloc_context` (`__malloc_context`) at `ctxAddr`,
    aligned byte-for-byte with `Pure.CTX_OFF_*`. -/
@[expose] def AllocCtx (ctxAddr : BitVec 64) (st : Pure.MallocngState) : X86.SepProp :=
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
  X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
  X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
  u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
  u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
  X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
  X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
  X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
  X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
  X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk

/-- x86-64 user-space VA ceiling (`X86_USER_VA_LIMIT = 0x7ffffffff000`) strengthening
    `Pure.MallocngStateInv st` for Linux x86-64. -/
@[expose] def X86VaBounds (st : Pure.MallocngState) : Prop :=
  (∀ a ∈ st.metaAreas, a.base.toNat + Pure.META_AREA_PAGE_BYTES ≤ X86_USER_VA_LIMIT.toNat) ∧
  (∀ g ∈ st.groups,
    g.metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
    g.groupAddr.toNat + (if 0 < g.mapPages then g.physBytes else 13 + (g.lastIdx + 1) * g.stride) ≤
      X86_USER_VA_LIMIT.toNat) ∧
  st.brkCur.toNat ≤ X86_USER_VA_LIMIT.toNat

theorem x86VaBounds_empty {brk0 : BitVec 64} (hlim : brk0.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    X86VaBounds (Pure.MallocngState.empty brk0) := by
  refine ⟨?_, ?_, hlim⟩
  · intro a ha; simp [Pure.MallocngState.empty] at ha
  · intro g hg; simp [Pure.MallocngState.empty] at hg

/-- Virtual-address slot credits owned at granularity `vg`. -/
@[expose] def VaSlots (vm : X86VmResources) (vg : VaGranularity) (k : Nat) : X86.SepProp :=
  vm.vaSlotsAt vg k

/-- Physical-memory and `VaSlots` pool owned by the allocator heap under VA granularity `vg`,
    with existential extra headroom `(physExtra, slotsExtra)` so freed/retained memory stays
    credited inside the heap invariant without leaking to callers. -/
@[expose] def SlabPool (vm : X86VmResources) (vg : VaGranularity) (physAvail slotsAvail : Nat) :
    X86.SepProp :=
  ∃ₛ physExtra slotsExtra : Nat,
    vm.physMem (physAvail + physExtra) ∗
    VaSlots vm vg (slotsAvail + slotsExtra)

theorem slabPool_mono {vm : X86VmResources} {vg : VaGranularity} {p₁ p₂ s₁ s₂ : Nat}
    (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) :
    SlabPool vm vg p₂ s₂ ⊢ SlabPool vm vg p₁ s₁ := by
  unfold SlabPool VaSlots
  refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ ((p₂ - p₁) + pe))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ ((s₂ - s₁) + se))
  have hpeq : p₁ + (p₂ - p₁ + pe) = p₂ + pe := by omega
  have hseq : s₁ + (s₂ - s₁ + se) = s₂ + se := by omega
  rw [hpeq, hseq]
  exact X86.Entails.rfl

/-- Concrete circular free-meta ring ownership over `st.freeMetaRing`. -/
@[expose] def FreeMetaRingSep (ring : List (BitVec 64)) : X86.SepProp :=
  sepList (fun (p : BitVec 64 × Nat) =>
    FreeMetaNode p.1 (Pure.ringPrev ring p.2) (Pure.ringNext ring p.2)) ring.zipIdx

/-- Complete concrete x86-64 `mallocng` heap invariant at link placement `pl`, VA granularity `vg`,
    and budget `(physAvail, slotsAvail)`, tying together:
    - pure structural invariant `Pure.MallocngStateInv st` + `X86VaBounds st`,
    - `__malloc_context` (`AllocCtx`) and unlocked `__malloc_lock = 0`,
    - all live `MetaSlot`s, `GroupAt`s, `MetaAreaAt`s, and `FreeMetaRingSep` nodes,
    - `X86.brkOwn st.brkStart st.brkCur`, and
    - physical-memory + `VaSlots` budget pool (`SlabPool vm vg physAvail slotsAvail`). -/
@[expose] def MallocngHeapInv (vm : X86VmResources) (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState) : X86.SepProp :=
  ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
  AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
  X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
  sepList MetaSlot st.groups ∗
  sepList (GroupAt vm vg) st.groups ∗
  sepList (MetaAreaAt vm vg st.secret) st.metaAreas ∗
  FreeMetaRingSep st.freeMetaRing ∗
  X86.brkOwn st.brkStart st.brkCur ∗
  SlabPool vm vg physAvail slotsAvail

/-- Downward budget monotonicity for `MallocngHeapInv`. -/
theorem mallocngHeapInv_mono {vm : X86VmResources} {vg : VaGranularity} {pl : LinkPlacement}
    {p₁ p₂ s₁ s₂ : Nat} {st : Pure.MallocngState}
    (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) :
    MallocngHeapInv vm vg pl p₂ s₂ st ⊢ MallocngHeapInv vm vg pl p₁ s₁ st := by
  unfold MallocngHeapInv
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (slabPool_mono hp hs))))))))

/-- Non-vacuity & initial heap formation: an empty `MallocngState.empty brk0` realizes
    `MallocngHeapInv vm vg pl physAvail slotsAvail` directly from initial `AllocCtx`, zero lock,
    `brkOwn`, `physMem`, and `VaSlots`. -/
theorem mallocngHeapInv_empty_intro {vm : X86VmResources} {vg : VaGranularity} {pl : LinkPlacement}
    {brk0 : BitVec 64} {physAvail slotsAvail : Nat}
    (hmin : Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat) :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.MallocngState.empty brk0) ∗
      X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
      X86.brkOwn brk0 brk0 ∗
      vm.physMem physAvail ∗
      VaSlots vm vg slotsAvail) ⊢
    MallocngHeapInv vm vg pl physAvail slotsAvail (Pure.MallocngState.empty brk0) := by
  have hPureLim : brk0.toNat + 2 ^ 40 ≤ Pure.PURE_USER_VA_LIMIT := by
    have hX : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by
      unfold X86_USER_VA_LIMIT Pure.PURE_USER_VA_LIMIT; decide
    omega
  have hInv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hPureLim
  have hVa : X86VaBounds (Pure.MallocngState.empty brk0) :=
    x86VaBounds_empty (by omega)
  unfold MallocngHeapInv FreeMetaRingSep SlabPool
  simp only [Pure.MallocngState.empty, List.zipIdx_nil, sepList_nil]
  refine X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.MallocngState.empty brk0) ∗
      X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
      X86.emp ∗ X86.emp ∗ X86.emp ∗ X86.emp ∗
      X86.brkOwn brk0 brk0 ∗
      (vm.physMem (physAvail + 0) ∗ VaSlots vm vg (slotsAvail + 0)))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_))))))
  exact X86.Entails.trans
    (X86.sepExists_intro (fun se => vm.physMem (physAvail + 0) ∗ VaSlots vm vg (slotsAvail + se)) 0)
    (X86.sepExists_intro (fun pe => ∃ₛ se, vm.physMem (physAvail + pe) ∗ VaSlots vm vg (slotsAvail + se)) 0)

/-! ## 6. Structural Focus & Update Laws (`MetaSlot`, `GroupAt`) -/

/-- Expose the `(prev, next)` link pointers of a `MetaSlot` separately from its immutable/mask body. -/
theorem metaSlot_split_links (g : Pure.GroupDesc) :
    MetaSlot g =
      ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
  unfold MetaSlot
  sep_perm

/-- Replace `(prevMeta, nextMeta)` on a `MetaSlot` without touching `mem`, masks, or flags. -/
theorem metaSlot_update_links (g : Pure.GroupDesc) (prev' next' : BitVec 64) :
    ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full prev' ∗
      X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full next') ∗
     (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
      X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
      X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
      X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) =
    MetaSlot { g with prevMeta := prev', nextMeta := next' } := by
  unfold MetaSlot
  sep_perm

/-- Focus a single slot `idx` inside `GroupAt vm vg g`. -/
theorem groupAt_extract_slot {vm : X86VmResources} {vg : VaGranularity} {g : Pure.GroupDesc}
    {idx : Nat} (hidx : idx < g.slots.length) :
    GroupAt vm vg g =
      (SlotAt g idx (g.slots[idx]'hidx) ∗
       (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
        GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1)
          (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
        (if 0 < g.mapPages then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          vm.anonRange g.groupAddr g.physBytes ∗
          vm.vmaTokenAt vg g.groupAddr g.physBytes
         else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp))) := by
  unfold GroupAt
  have hlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hget : (g.slots.zipIdx[idx]'hlen) = (g.slots[idx]'hidx, idx) := by
    simp [List.getElem_zipIdx]
  rw [sepList_extract (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) g.slots.zipIdx idx hlen,
    hget]
  dsimp only [Prod.fst, Prod.snd]
  sep_perm

/-- Unpack `GroupActiveIdxAt g` into an existentially quantified byte `b` whose low 5 bits equal
    `g.activeIdx % 32` (together with a close-back proof after either leaving `b` unchanged or
    updating the low 5 bits to `newAct < 32` via `(b &&& 0xe0) ||| newAct`). -/
theorem groupActiveIdxAt_open (g : Pure.GroupDesc) (hAct : g.activeIdx < 32) :
    GroupActiveIdxAt g ⊢
      ∃ₛ b : BitVec 8,
        ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
          (0 < g.mapPages → b = BitVec.ofNat 8 g.activeIdx)⌝ ∗
        X86.ptsToU8 (g.groupAddr + 8#64) .full b := by
  unfold GroupActiveIdxAt
  by_cases hMp : 0 < g.mapPages
  · simp only [hMp, ↓reduceIte]
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (BitVec.ofNat 8 g.activeIdx))
    have hMask : BitVec.ofNat 8 g.activeIdx &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) := by
      have hfin : ∀ a : Fin 32, BitVec.ofNat 8 a.val &&& 0x1f#8 = BitVec.ofNat 8 (a.val % 32) := by decide
      exact hfin ⟨g.activeIdx, hAct⟩
    exact X86.pure_sepConj_intro_left ⟨hMask, fun _ => rfl⟩ X86.Entails.rfl
  · simp only [hMp, ↓reduceIte]
    refine X86.sepExists_elim fun b => X86.pure_sepConj_elim_left fun hb => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ b)
    exact X86.pure_sepConj_intro_left ⟨hb, fun h => False.elim h⟩ X86.Entails.rfl

/-- Repack `GroupActiveIdxAt { g with activeIdx := newAct }` after a 5-bit RMW
    `b' = ((b.zeroExtend 32 &&& 0xffffffe0) ||| (newAct &&& 0x1f)).truncate 8`. -/
theorem groupActiveIdxAt_of_rmw (g : Pure.GroupDesc) {b : BitVec 8} {newAct : Nat}
    (hNew : newAct < 32) (hMpZero : 0 < g.mapPages → b &&& 0xe0#8 = 0#8) :
    let b' : BitVec 8 :=
      (((BitVec.ofNat 32 newAct &&& 0x1f#32) |||
        (b.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8)
    X86.ptsToU8 (g.groupAddr + 8#64) .full b' ⊢
      GroupActiveIdxAt { g with activeIdx := newAct } := by
  intro b'
  unfold GroupActiveIdxAt
  by_cases hMp : 0 < g.mapPages
  · simp only [hMp, ↓reduceIte]
    have hHi0 := hMpZero hMp
    have hEq : b' = BitVec.ofNat 8 newAct := by
      have hfin : ∀ (a : Fin 32) (x : BitVec 8), x &&& 0xe0#8 = 0#8 →
          (((BitVec.ofNat 32 a.val &&& 0x1f#32) ||| (x.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) =
            BitVec.ofNat 8 a.val := by decide
      exact hfin ⟨newAct, hNew⟩ b hHi0
    rw [hEq]; exact X86.Entails.rfl
  · simp only [hMp, ↓reduceIte]
    have hLo : b' &&& 0x1f#8 = BitVec.ofNat 8 (newAct % 32) := by
      have hfin : ∀ (a : Fin 32) (x : BitVec 8),
          ((((BitVec.ofNat 32 a.val &&& 0x1f#32) ||| (x.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) &&& 0x1f#8) =
            BitVec.ofNat 8 (a.val % 32) := by decide
      exact hfin ⟨newAct, hNew⟩ b
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ b')
    exact X86.pure_sepConj_intro_left hLo X86.Entails.rfl

/-- Shift-by-`activeByte` identity on x86-64: `2#32 <<< ((b.zeroExtend 32).toNat % 32)` depends only on
    `b &&& 0x1f#8` because 32-bit x86-64 `SHL` masks the shift count mod 32. -/
theorem shl2_activeByte_eq {b : BitVec 8} {act : Nat}
    (hAct : act < 32) (hb : b &&& 0x1f#8 = BitVec.ofNat 8 (act % 32)) :
    ((2#32 : BitVec 32) <<< ((b.zeroExtend 32).toNat % 32)) = (2#32 <<< BitVec.ofNat 32 act) ∧
    (b.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 act := by
  have hfin : ∀ (a : Fin 32) (x : BitVec 8),
      x &&& 0x1f#8 = BitVec.ofNat 8 (a.val % 32) →
      ((2#32 : BitVec 32) <<< ((x.zeroExtend 32).toNat % 32)) = (2#32 <<< BitVec.ofNat 32 a.val) ∧
      (x.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 a.val := by decide
  exact hfin ⟨act, hAct⟩ b hb

end VerifiedLibraries.MallocngX86
