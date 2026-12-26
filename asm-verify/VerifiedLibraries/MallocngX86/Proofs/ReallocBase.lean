/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.HeapP

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.HeapOps

/-!
# Shared Helpers for x86-64 `__libc_realloc` (`ReallocBase`)

Provides `.rodata` byte extraction for `debruijn32_3475Atom`, `size_to_class` bit-twiddling
identities, `X86VaBounds` / `AllocatorExtraInv` preservation for in-place and `mremap`
resizing, and the open-state contract `libcReallocGrowOpenFnSpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.Realloc

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. Persistent `.rodata` Extraction for `debruijn32_3475Atom` -/

private theorem debruijn32_3475_meta :
    debruijn32_3475Atom.size = 32 ∧
    debruijn32_3475Atom.relocs = [] ∧
    debruijn32_3475Atom.bytes.length = 32 := by
  decide

private theorem debruijn32Bytes_slice_eq_u8 {i : Nat} (hi : i < 32) :
    (Pure.debruijn32Bytes.drop i).take 1 = [Pure.debruijn32Bytes.getD i 0#8] := by
  have hfin : i = (⟨i, hi⟩ : Fin 32).val := rfl
  rw [hfin]
  generalize (⟨i, hi⟩ : Fin 32) = j
  revert j; decide

/-- Extract persistent 8-bit `ptsTo` for `debruijn32[i]` (`i < 32`) from
    `RODataAtomLoaded debruijn32_3475Atom pl`. -/
public theorem rodata_debruijn32_3475_u8 (pl : LinkPlacement) {i : Nat} (hi : i < 32) :
    RODataAtomLoaded debruijn32_3475Atom pl ⊢
      X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 i) .discarded
        [Pure.debruijn32Bytes.getD i 0#8] := by
  rcases debruijn32_3475_meta with ⟨hsz, hrel, hlen⟩
  have hsub : i + 1 ≤ _root_.X86.ObjLink.x86RelocArch.dataSize debruijn32_3475Atom := by
    change i + 1 ≤ debruijn32_3475Atom.size; omega
  have hSlice :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_slice (Prop_ := X86.SepProp)
      (arch := _root_.X86.ObjLink.x86RelocArch) (atom := debruijn32_3475Atom) (pl := pl)
      (off := i) (len := 1) hsub hrel
      (by change debruijn32_3475Atom.bytes.length = debruijn32_3475Atom.size; omega)
  change RODataAtomLoaded debruijn32_3475Atom pl ⊢
    X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 i) .discarded
      ((debruijn32_3475Atom.bytes.drop i).take 1) at hSlice
  rw [debruijn32_3475Atom_bytes_eq, debruijn32Bytes_slice_eq_u8 hi] at hSlice
  exact hSlice

/-! ## 2. `size_to_class` Bit-Twiddling Lemmas -/

public theorem realloc_k_base_eq (b : BitVec 8) (hLo : 3 ≤ b.toNat) (hHi : b.toNat ≤ 12) :
    BitVec.signExtend 32 b = BitVec.ofNat 32 b.toNat ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.toNat) <<< 2 + 0xfffffffffffffffc#64) =
      BitVec.ofNat 32 ((b.toNat - 1) * 4) ∧
    BitVec.signExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b.toNat - 1) * 4)) + 1#64)) =
      BitVec.ofNat 64 ((b.toNat - 1) * 4 + 1) ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b.toNat - 1) * 4)) + 2#64) =
      BitVec.ofNat 32 ((b.toNat - 1) * 4 + 2) := by
  have hB : b = BitVec.ofNat 8 (b.toNat - 3 + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : b.toNat - 3 + 3 < 2 ^ 8)]; omega
  have hAll : ∀ i : Fin 10,
      let b0 := BitVec.ofNat 8 (i.1 + 3)
      BitVec.signExtend 32 b0 = BitVec.ofNat 32 b0.toNat ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b0.toNat) <<< 2 + 0xfffffffffffffffc#64) =
        BitVec.ofNat 32 ((b0.toNat - 1) * 4) ∧
      BitVec.signExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b0.toNat - 1) * 4)) + 1#64)) =
        BitVec.ofNat 64 ((b0.toNat - 1) * 4 + 1) ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((b0.toNat - 1) * 4)) + 2#64) =
        BitVec.ofNat 32 ((b0.toNat - 1) * 4 + 2) := by
    decide
  rw [hB]
  exact hAll ⟨b.toNat - 3, by omega⟩

public theorem realloc_smear_p2_eq (d : BitVec 32) :
    let a0 := d >>> 2 ||| d >>> 1
    let a1 := a0 ||| a0 >>> 2
    let a2 := a1 ||| a1 >>> 4
    let a3 := a2 ||| a2 >>> 8
    ~~~a3 &&& BitVec.truncate 32 (BitVec.zeroExtend 64 a3 + 1#64) = Pure.sizeClassBitSmearP2 d := by
  dsimp only [Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear]
  generalize (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2 |||
    (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2) >>> 4 |||
    (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2 |||
      (d >>> 2 ||| d >>> 1 ||| (d >>> 2 ||| d >>> 1) >>> 2) >>> 4) >>> 8) = x
  have hAdd : BitVec.truncate 32 (BitVec.zeroExtend 64 x + 1#64) = x + 1#32 := by bv_omega
  rw [hAdd, BitVec.and_comm]

/-! ## 3. `X86VaBounds` & `AllocatorExtraInv` Preservation -/

private theorem list_map_sum_set {α : Type} (f : α → Nat) (xs : List α) {i : Nat}
    (hi : i < xs.length) (x' : α) :
    ((xs.set i x').map f).sum + f (xs[i]'hi) = (xs.map f).sum + f x' := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp; omega
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      have h := ih hk
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

public theorem inPlaceResize_vaBounds {st : Pure.MallocngState}
    {gPos idx aid newReq offUnits : Nat}
    (hVa : X86VaBounds st) (hgPos : gPos < st.groups.length) :
    X86VaBounds (Pure.inPlaceResizeState st gPos idx aid newReq offUnits) := by
  dsimp only [Pure.inPlaceResizeState]
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only
  refine ⟨hVa.1, fun g' hg' => ?_, hVa.2.2⟩
  rcases List.mem_iff_getElem.mp hg' with ⟨j, hj, rfl⟩
  rw [List.length_set] at hj
  by_cases hjg : j = gPos
  · subst hjg
    simp only [List.getElem_set_self]
    exact hVa.2.1 (st.groups[j]'hgPos) (List.getElem_mem hgPos)
  · rw [List.getElem_set_ne (Ne.symm hjg)]
    exact hVa.2.1 (st.groups[j]'hj) (List.getElem_mem hj)

public theorem inPlaceResize_allocatorExtraInv {st : Pure.MallocngState}
    {gPos idx aid newReq offUnits physAvail physOut : Nat}
    (hgPos : gPos < st.groups.length) (hLe : physOut ≤ physAvail) :
    AllocatorExtraInv physAvail st ⊢
      AllocatorExtraInv physOut (Pure.inPlaceResizeState st gPos idx aid newReq offUnits) := by
  let g' : Pure.GroupDesc :=
    { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc aid newReq offUnits) }
  have hSt : Pure.inPlaceResizeState st gPos idx aid newReq offUnits =
      { st with groups := st.groups.set gPos g' } := by
    simp [Pure.inPlaceResizeState, hgPos, g']
  rw [hSt]
  unfold AllocatorExtraInv
  refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨h1, h2, h3⟩ => X86.pure_intro ⟨?_, h2, h3⟩)
  have hSum := list_map_sum_set Pure.GroupDesc.physBytes st.groups hgPos g'
  have hPhysEq : Pure.GroupDesc.physBytes g' = Pure.GroupDesc.physBytes (st.groups[gPos]'hgPos) := rfl
  rw [hPhysEq] at hSum
  dsimp only; omega

public theorem mremapResize_vaBounds {st : Pure.MallocngState}
    {gPos aid newReq offUnits newPages : Nat} {newGroupAddr : BitVec 64}
    (hVa : X86VaBounds st) (hgPos : gPos < st.groups.length)
    (hNewVa : newGroupAddr.toNat + newPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hNewPos : 0 < newPages) :
    X86VaBounds (Pure.mremapResizeState st gPos newGroupAddr newPages aid newReq offUnits) := by
  dsimp only [Pure.mremapResizeState]
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only
  refine ⟨hVa.1, fun g' hg' => ?_, hVa.2.2⟩
  rcases List.mem_iff_getElem.mp hg' with ⟨j, hj, rfl⟩
  rw [List.length_set] at hj
  by_cases hjg : j = gPos
  · subst hjg
    simp only [List.getElem_set_self, Pure.mremapResizeGroup, Pure.GroupDesc.physBytes]
    refine ⟨(hVa.2.1 _ (List.getElem_mem hgPos)).1, ?_⟩
    simp only [hNewPos, ↓reduceIte]
    omega
  · rw [List.getElem_set_ne (Ne.symm hjg)]
    exact hVa.2.1 _ (List.getElem_mem hj)

public theorem mremapResize_allocatorExtraInv {st : Pure.MallocngState}
    {gPos aid newReq offUnits newPages physAvail physOut : Nat} {newGroupAddr : BitVec 64}
    (hgPos : gPos < st.groups.length)
    (hBudget : newPages * 4096 + physOut ≤ (st.groups[gPos]'hgPos).physBytes + physAvail) :
    AllocatorExtraInv physAvail st ⊢
      AllocatorExtraInv physOut
        (Pure.mremapResizeState st gPos newGroupAddr newPages aid newReq offUnits) := by
  let g' := Pure.mremapResizeGroup (st.groups[gPos]'hgPos) newGroupAddr newPages aid newReq offUnits
  have hSt : Pure.mremapResizeState st gPos newGroupAddr newPages aid newReq offUnits =
      { st with groups := st.groups.set gPos g' } := by
    simp [Pure.mremapResizeState, hgPos, g']
  rw [hSt]
  unfold AllocatorExtraInv
  refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨h1, h2, h3⟩ => X86.pure_intro ⟨?_, h2, h3⟩)
  have hSum := list_map_sum_set Pure.GroupDesc.physBytes st.groups hgPos g'
  have hPhysNew : Pure.GroupDesc.physBytes g' = newPages * 4096 := by
    simp [g', Pure.GroupDesc.physBytes, Pure.mremapResizeGroup]
  rw [hPhysNew] at hSum
  dsimp only; omega

/-! ## 4. Open-State Contract for `__libc_realloc` (`p ≠ 0`, Grow) -/

/-- Open-state System V AMD64 contract for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`,
    `bs.length ≤ oldReq ≤ newReq ≤ maxReq`, `1 ≤ newReq`) over `MallocngHeapInv` +
    `AllocatorExtraInv` + `ErrnoOwn tp`.
    Handles all three live paths (in-place slack resize, `mremap` grow for `sc = 63`,
    and `malloc + memcpy + free` fallback). -/
@[expose] public def libcReallocGrowOpenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp : BitVec 64) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (gPos idx oldAid offUnits : Nat) (hgPos : gPos < st.groups.length)
    (stackNeed : Nat := 80) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 newReqBv :: _ =>
          let newReq := newReqBv.toNat
          let g := st.groups[gPos]'hgPos
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧
            p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
            (∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits) ∧
            bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ maxReq ∧
            Pure.reallocPhysCost newReq ≤ physAvail ∧
            Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st ∗
          ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | _ :: .int .w64 newReqBv :: _, [.int .w64 newPtr] =>
          let newReq := newReqBv.toNat
          let physOut := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
          let slotsOut := slotsAvail - Pure.reallocSlotsCost newReq
          ∃ₛ (st' : Pure.MallocngState) (gPos' idx' newAid offUnits' : Nat),
            ∃ₛ (hgPos' : gPos' < st'.groups.length),
              ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat ∧
                newPtr.toNat + newReq ≤ 2 ^ 64 ∧
                newPtr = (st'.groups[gPos']'hgPos').slotAddr idx' +
                  BitVec.ofNat 64 (Pure.UNIT * offUnits') ∧
                (∃ hidx' : idx' < (st'.groups[gPos']'hgPos').slots.length,
                  (st'.groups[gPos']'hgPos').slots[idx']'hidx' =
                    .userAlloc newAid newReq offUnits') ∧
                (newAid = oldAid ∨ st.allocTable newAid = none) ∧
                (∀ k, k ≠ oldAid → k ≠ newAid → st'.allocTable k = st.allocTable k) ∧
                (newAid ≠ oldAid → st'.allocTable oldAid = some []) ∧
                st'.allocTable newAid = some (Pure.encodeBlockInfo
                  { ptr := newPtr, reqSize := newReq,
                    groupId := (st'.groups[gPos']'hgPos').groupId,
                    slotIdx := idx', offUnits := offUnits',
                    sc := (st'.groups[gPos']'hgPos').sc,
                    mapPages := (st'.groups[gPos']'hgPos').mapPages })⌝ ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              MallocngHeapInv x86VmResources vg pl physOut slotsOut st' ∗
              AllocatorExtraInv physOut st' ∗
              ErrnoOwn tp
        | _, _ => ⌜False⌝ }

/-! ## 5. Open-Step `HeapP` Contracts & `VaGranularity` Bounds -/

/-- Per-allocation metadata token backed by `ghost.frag γ aid .full (Pure.encodeBlockInfo info)`,
    definitionally equal to `Turnkey.MallocngX86Block`. -/
@[expose] public def MallocngX86BlockP
    (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (γ : ghost.GName) (ptr : BitVec 64) (req : Nat) : X86.SepProp :=
  ∃ₛ (aid : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
    ghost.frag γ aid .full (Pure.encodeBlockInfo info)

/-- Step contract for `__libc_malloc_impl(req)` (`1 ≤ req ≤ maxReq`) transitioning
    `heapIn → heapOut`. Definitionally equal to `mallocFnSpec` when `heapIn = heapOut`. -/
@[expose] public def mallocStepFnSpec
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := (mallocFnSpec heapIn block physAvail slotsAvail stackNeed maxReq).spec.pre
      post := (mallocFnSpec heapOut block physAvail slotsAvail stackNeed maxReq).spec.post }

@[simp] public theorem mallocStepFnSpec_same
    (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail stackNeed maxReq : Nat) :
    mallocStepFnSpec heap heap block physAvail slotsAvail stackNeed maxReq =
      mallocFnSpec heap block physAvail slotsAvail stackNeed maxReq := rfl

/-- Fixed-`req` step contract for `__libc_malloc_impl(req)` transitioning `heapIn → heapOut`. -/
@[expose] public def mallocReqStepFnSpec
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          ⌜reqBv.toNat = req ∧
            1 ≤ req ∧
            req ≤ Pure.MAX_MALLOC_REQ ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heapIn physAvail slotsAvail
        | _ => ⌜False⌝
      post := (mallocFnSpec heapOut block physAvail slotsAvail stackNeed Pure.MAX_MALLOC_REQ).spec.post }

/-- Step contract for `__libc_free(ptr)` (`ptr ≠ 0`) transitioning `heapIn → heapOut`.
    Definitionally equal to `freeFnSpec` when `heapIn = heapOut`. -/
@[expose] public def freeStepFnSpec
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := (freeFnSpec heapIn block ptr req physAvail slotsAvail stackNeed).spec.pre
      post := (freeFnSpec heapOut block ptr req physAvail slotsAvail stackNeed).spec.post }

@[simp] public theorem freeStepFnSpec_same
    (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    freeStepFnSpec heap heap block ptr req physAvail slotsAvail stackNeed =
      freeFnSpec heap block ptr req physAvail slotsAvail stackNeed := rfl

/-- Step contract for `__libc_realloc(NULL, req)` (`1 ≤ req ≤ maxReq`) transitioning
    `heapIn → heapOut`. Definitionally equal to `reallocNullFnSpec` when `heapIn = heapOut`. -/
@[expose] public def reallocNullStepFnSpec
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := (reallocNullFnSpec heapIn block physAvail slotsAvail stackNeed maxReq).spec.pre
      post := (reallocNullFnSpec heapOut block physAvail slotsAvail stackNeed maxReq).spec.post }

@[simp] public theorem reallocNullStepFnSpec_same
    (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail stackNeed maxReq : Nat) :
    reallocNullStepFnSpec heap heap block physAvail slotsAvail stackNeed maxReq =
      reallocNullFnSpec heap block physAvail slotsAvail stackNeed maxReq := rfl

/-- Step contract for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`, `oldReq ≤ newReq ≤ maxReq`)
    transitioning `heapIn → heapOut`. Definitionally equal to `reallocGrowFnSpec` when
    `heapIn = heapOut`. -/
@[expose] public def reallocGrowStepFnSpec
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := (reallocGrowFnSpec heapIn block ptr bs oldReq physAvail slotsAvail stackNeed maxReq).spec.pre
      post := (reallocGrowFnSpec heapOut block ptr bs oldReq physAvail slotsAvail stackNeed maxReq).spec.post }

@[simp] public theorem reallocGrowStepFnSpec_same
    (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed maxReq : Nat) :
    reallocGrowStepFnSpec heap heap block ptr bs oldReq physAvail slotsAvail stackNeed maxReq =
      reallocGrowFnSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed maxReq := rfl

/-- Granularity-parameterized `realloc(ptr, newReq)` contract stepping `heapIn → heapOut`
    (`newReq ≤ maxMallocReqAt vg`). -/
@[expose] public def reallocGrowStepFnSpecAt (vg : VaGranularity)
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : FnSpec :=
  reallocGrowStepFnSpec heapIn heapOut block ptr bs oldReq physAvail slotsAvail stackNeed
    (maxMallocReqAt vg)

@[simp] public theorem reallocGrowStepFnSpecAt_gib64
    (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    reallocGrowStepFnSpecAt .gib64 heap heap block ptr bs oldReq physAvail slotsAvail stackNeed =
      reallocGrowFnSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed Pure.MAX_MALLOC_REQ := rfl

/-- Fixed-`newReq` step contract for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`) transitioning
    `heapIn → heapOut`, gated directly on `Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes`. -/
@[expose] public def reallocGrowReqStepFnSpec (vg : VaGranularity)
    (heapIn heapOut : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 newReqBv :: _ =>
          ⌜p = ptr ∧
            newReqBv.toNat = newReq ∧
            ptr ≠ 0#64 ∧
            bs.length ≤ oldReq ∧
            oldReq ≤ newReq ∧
            1 ≤ newReq ∧
            newReq ≤ Pure.MAX_MALLOC_REQ ∧
            Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes ∧
            Pure.reallocPhysCost newReq ≤ physAvail ∧
            Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          block ptr oldReq ∗
          heapIn physAvail slotsAvail
        | _ => ⌜False⌝
      post := (reallocGrowFnSpec heapOut block ptr bs oldReq physAvail slotsAvail stackNeed
        Pure.MAX_MALLOC_REQ).spec.post }

/-- Fixed-`newReq` in-place slack-resize preservation obligation (`P → R`) exposing `st.allocTable`. -/
public abbrev ReallocInplaceReqStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (ptr : BitVec 64) (oldReq newReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId : Nat) (info : Pure.BlockInfo)
    (gPos idx off : Nat) (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    st.allocTable allocId = some (Pure.encodeBlockInfo info) →
    info.ptr = ptr → info.reqSize = oldReq →
    ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc < 48 → oldReq ≤ newReq →
    newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off → newReq ≤ 131051 →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    R (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra)

/-- Fixed-`newReq` `MMAP_SC` `mremap` resize preservation obligation (`P → R`) exposing `st.allocTable`. -/
public abbrev ReallocMremapReqStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (ptr : BitVec 64) (oldReq newReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId : Nat) (info : Pure.BlockInfo)
    (gPos off : Nat) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (newBase : BitVec 64) (newPages : Nat),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    st.allocTable allocId = some (Pure.encodeBlockInfo info) →
    info.ptr = ptr → info.reqSize = oldReq →
    ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (16 * off) →
    (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → (st.groups[gPos]'hgPos).mapPages ≤ newPages →
    newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) →
    oldReq ≤ newReq → Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
    Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % AsmCore.PAGE_SIZE = 0 →
    newBase.toNat + newPages * 4096 ≤ X86_USER_VA_LIMIT.toNat →
    R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      physExtra
      (slotsAvail - (AtomSep.vmaTokenSlotCost vg (newPages * 4096) -
        AtomSep.vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096)))
      slotsExtra

public theorem reallocInplaceReqStepAt_of_step {vg : VaGranularity} {P R : HeapStatePred}
    {ptr : BitVec 64} {oldReq newReq physAvail slotsAvail : Nat}
    (h : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail) :
    ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail := by
  intro st pe se allocId _info gPos idx off hgPos hidx hInv hCap hP _ _ _ _ hSl
    hSc48 hGrow hFit hLe131 hPhys hSlots
  exact h st pe se allocId newReq gPos idx off hgPos hidx hInv hCap hP hSl
    hSc48 hGrow hFit hLe131 hPhys hSlots

public theorem reallocMremapReqStepAt_of_step {vg : VaGranularity} {P R : HeapStatePred}
    {ptr : BitVec 64} {oldReq newReq physAvail slotsAvail : Nat}
    (hNewMax : newReq ≤ maxMallocReqAt vg)
    (h : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail) :
    ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail := by
  intro st pe se allocId _info gPos off hgPos hidx0 newBase newPages hInv hCap hP _ _ _ _
    hSl hSc63 hMpLe hPagesEq hGrow hThr _ _ hPhys hSlots hMin hAlign hVa
  exact h st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hInv hCap hP
    hSl hSc63 hMpLe hPagesEq hGrow hThr hNewMax hPhys hSlots hMin hAlign hVa

public theorem mmapAllocPageBytes_mono {r₁ r₂ o₁ o₂ : Nat} (hr : r₁ ≤ r₂) (ho : o₁ ≤ o₂) :
    Pure.mmapAllocPageBytes r₁ o₁ ≤ Pure.mmapAllocPageBytes r₂ o₂ := by
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

public theorem mmapAllocPageBytes_maxMallocReqAt_le_maxVmaBytes {vg : VaGranularity}
    (hvg : vg ≠ .mib64) :
    Pure.mmapAllocPageBytes (maxMallocReqAt vg) 4080 ≤ vg.maxVmaBytes := by
  cases vg with
  | mib64 => exact absurd rfl hvg
  | gib64 | gib2 | gib1 | mib512 | mib256 => decide

public theorem vmaTokenSlotCost_eq_two_of_le_maxVmaBytes {vg : VaGranularity} {sz : Nat}
    (hle : sz ≤ vg.maxVmaBytes) :
    AtomSep.vmaTokenSlotCost vg sz = 2 := by
  cases vg with
  | mib64 =>
    have hmax : VaGranularity.mib64.maxVmaBytes = 2 ^ 26 := rfl
    rw [hmax] at hle
    simp only [AtomSep.vmaTokenSlotCost, hle, ↓reduceIte]
  | gib64 | gib2 | gib1 | mib512 | mib256 => rfl

end VerifiedLibraries.MallocngX86.Realloc
