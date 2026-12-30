/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeNull

/-!
# Deterministic CT Trace Deltas for Fast-Path `malloc` (`VerifiedLibraries.Mallocng.Proofs.Ct.MallocDelta`)

Placement-generic deterministic CT effect trace deltas and soundness certificates (`noSvcEffects`
and `ctTrace?`) for:
1. Pre-excl `malloc` / `__libc_malloc_impl` (`size_to_class` + active-slot lookup) -> `alloc_slot`
   up to the LL/SC loop entry (`+0x1cc`): `libcMallocImplSizeClassCtDelta`, `allocSlotPreExclCtDelta`,
   `libcMallocImplPreExclCtDelta`, `mallocPreExclCtDelta`;
2. Post-excl `alloc_slot` (`+0x1e0` -> `ret`) -> `__unlock` fast path -> `__libc_malloc_impl`
   inlined `enframe` -> `ret`: `allocSlotPostExclCtDelta`, `libcMallocImplPostExclCtDelta`,
   `mallocPostExclCtDelta`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Pre-Excl Trace Deltas (`malloc` → `__libc_malloc_impl` → `alloc_slot + 0x1cc`) -/

/-- Deterministic CT trace delta for the inlined `size_to_class(n)` segment of
    `__libc_malloc_impl` (`+0x048 .. +0x0c0` landing at `+0x0c4`). -/
@[expose] public def libcMallocImplSizeClassCtDelta (pl : LinkPlacement) (n : Nat) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let roDeb := pl.atomAddr debruijn32_4681Atom.id
  let q := (n + 3) / 16
  if q ≤ 9 then
    [.pc (mi + 0x48#64), .branch true, .pc (mi + 0xc0#64)]
  else
    let uNeed := q + 1
    let w1 : BitVec 32 := BitVec.ofNat 32 uNeed
    let debIdx := Pure.sizeClassDebruijnIdx w1
    let k := (Pure.debruijn32Bytes.getD debIdx 0#8).toNat
    let base := (k - 1) * 4
    let cur := if Pure.sizeClassUnits (base + 1) < uNeed then base + 2 else base
    [.pc (mi + 0x48#64), .branch false] ++
    pcRangeEffects mi 0x4c 16 ++
    [.pc (mi + 0x8c#64), .memRead (roDeb + BitVec.ofNat 64 debIdx) 1] ++
    pcRangeEffects mi 0x90 4 ++
    [.pc (mi + 0xa0#64), .memRead (roSc + BitVec.ofNat 64 (2 * (base + 1))) 2] ++
    pcRangeEffects mi 0xa4 3 ++
    [.pc (mi + 0xb0#64), .memRead (roSc + BitVec.ofNat 64 (2 * cur)) 2,
     .pc (mi + 0xb4#64)] ++
    (if uNeed ≤ Pure.sizeClassUnits cur then
       [.pc (mi + 0xb8#64), .branch true]
     else
       [.pc (mi + 0xb8#64), .branch false, .pc (mi + 0xbc#64), .pc (mi + 0xc0#64)])

/-- Deterministic CT trace delta for `alloc_slot` entry (`+0x000`) up to the LL/SC loop
    entry (`+0x1cc`). -/
@[expose] public def allocSlotPreExclCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) : List Effect :=
  let a := pl.atomAddr alloc_slotAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let activeAddr := ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)
  [.pc a, .memWrite sp2 8, .memWrite (sp2 + 8#64) 8,
   .pc (a + 0x04#64),
   .pc (a + 0x08#64), .memWrite (sp2 + 0x30#64) 8, .memWrite (sp2 + 0x38#64) 8,
   .pc (a + 0x0c#64),
   .pc (a + 0x10#64), .memWrite (sp2 + 0x20#64) 8, .memWrite (sp2 + 0x28#64) 8] ++
  pcRangeEffects a 0x14 2 ++
  [.pc (a + 0x1c#64), .memWrite (sp2 + 0x40#64) 8, .memWrite (sp2 + 0x48#64) 8] ++
  pcRangeEffects a 0x20 3 ++
  [.pc (a + 0x2c#64), .memRead activeAddr 8,
   .pc (a + 0x30#64), .branch false,
   .pc (a + 0x34#64), .memRead (metaAddr + 0x18#64) 4,
   .pc (a + 0x38#64), .branch false,
   .pc (a + 0x3c#64), .memWrite (sp2 + 0x10#64) 8, .memWrite (sp2 + 0x18#64) 8,
   .pc (a + 0x40#64), .memWrite (sp2 + 0x50#64) 8, .memWrite (sp2 + 0x58#64) 8,
   .pc (a + 0x44#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (a + 0x48#64), .memRead (metaAddr + 0x08#64) 8,
   .pc (a + 0x4c#64), .branch true,
   .pc (a + 0xa0#64),
   .pc (a + 0xa4#64), .memWrite activeAddr 8,
   .pc (a + 0xa8#64), .memRead (metaAddr + 0x20#64) 1,
   .pc (a + 0xac#64),
   .pc (a + 0xb0#64), .memRead (metaAddr + 0x1c#64) 4] ++
  pcRangeEffects a 0xb4 4 ++
  [.pc (a + 0xc4#64), .branch false,
   .pc (a + 0xc8#64), .memRead (metaAddr + 0x10#64) 8,
   .pc (a + 0xcc#64),
   .pc (a + 0xd0#64), .memRead (group + 0x08#64) 1] ++
  pcRangeEffects a 0xd4 5 ++
  [.pc (a + 0xe8#64), .branch true,
   .pc (a + 0x108#64), .memRead (metaAddr + 0x18#64) 4,
   .pc (a + 0x10c#64), .branch false,
   .pc (a + 0x110#64), .memRead (metaAddr + 0x10#64) 8] ++
  pcRangeEffects a 0x114 2 ++
  [.pc (a + 0x11c#64), .memRead (group + 0x08#64) 1] ++
  pcRangeEffects a 0x120 5 ++
  [.pc (a + 0x1c4#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (a + 0x1c8#64)]

/-- Deterministic CT trace delta for `__libc_malloc_impl` entry (`+0x000`) through the `BL alloc_slot`
    call up to `alloc_slot + 0x1cc`. -/
@[expose] public def libcMallocImplPreExclCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (sp : BitVec 64) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let libc := pl.symAddr "__libc"
  let sc := mallocngSizeClass n
  let sp1 := sp - 0x50#64
  let sp2 := sp - 0xb0#64
  [.pc mi, .memWrite sp1 8, .memWrite (sp1 + 8#64) 8] ++
  pcRangeEffects mi 0x04 4 ++
  [.pc (mi + 0x14#64), .branch false,
   .pc (mi + 0x18#64), .memWrite (sp1 + 0x10#64) 8, .memWrite (sp1 + 0x18#64) 8] ++
  pcRangeEffects mi 0x1c 2 ++
  [.pc (mi + 0x24#64), .memWrite (sp1 + 0x20#64) 8, .memWrite (sp1 + 0x28#64) 8] ++
  pcRangeEffects mi 0x28 2 ++
  [.pc (mi + 0x30#64), .memWrite (sp1 + 0x30#64) 8, .memWrite (sp1 + 0x38#64) 8,
   .pc (mi + 0x34#64), .memWrite (sp1 + 0x40#64) 8,
   .pc (mi + 0x38#64), .branch false] ++
  pcRangeEffects mi 0x3c 3 ++
  libcMallocImplSizeClassCtDelta pl n ++
  pcRangeEffects mi 0xc4 3 ++
  [.pc (mi + 0xd0#64), .memRead (libc + 3#64) 1,
   .pc (mi + 0xd4#64),
   .pc (mi + 0xd8#64), .branch false] ++
  pcRangeEffects mi 0xdc 3 ++
  [.pc (mi + 0xe8#64), .memRead (ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)) 8] ++
  pcRangeEffects mi 0xec 2 ++
  [.pc (mi + 0xf4#64), .branch true,
   .pc (mi + 0x150#64), .branch false,
   .pc (mi + 0x154#64), .memRead (metaAddr + 0x18#64) 4] ++
  pcRangeEffects mi 0x158 2 ++
  [.pc (mi + 0x160#64), .branch true] ++
  pcRangeEffects mi 0x2f4 3 ++
  allocSlotPreExclCtDelta pl metaAddr group sc sp2

/-- Deterministic CT trace delta for `malloc` (`b __libc_malloc_impl`) up to `alloc_slot + 0x1cc`. -/
@[expose] public def mallocPreExclCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (sp : BitVec 64) : List Effect :=
  .pc (pl.atomAddr mallocAtom.id) :: libcMallocImplPreExclCtDelta pl metaAddr group n sp

/-! ## 2. Post-Excl Trace Deltas (`alloc_slot + 0x1e0` → `__unlock` → `enframe` → `ret`) -/

/-- Deterministic CT trace delta for `alloc_slot` after the LL/SC loop (`+0x1e0` -> `ret`). -/
@[expose] public def allocSlotPostExclCtDelta (pl : LinkPlacement)
    (metaAddr : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) : List Effect :=
  let a := pl.atomAddr alloc_slotAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let roDeb := pl.atomAddr debruijn32_4681Atom.id
  [.pc (a + 0x1e0#64),
   .pc (a + 0x1e4#64), .memWrite (metaAddr + 0x18#64) 4,
   .pc (a + 0x1e8#64), .branch false,
   .pc (a + 0x1ec#64), .memRead (metaAddr + 0x20#64) 2] ++
  pcRangeEffects a 0x1f0 3 ++
  (if 7 ≤ sc.val ∧ sc.val ≤ 38 then
     [.pc (a + 0x1fc#64), .branch true,
      .pc (a + 0x254#64), .pc (a + 0x258#64),
      .pc (a + 0x25c#64), .memRead (ctx + BitVec.ofNat 64 (0x370 + (sc.val - 7))) 1,
      .pc (a + 0x260#64), .branch true]
   else
     [.pc (a + 0x1fc#64), .branch false]) ++
  [.pc (a + 0x200#64), .memRead (sp2 + 0x10#64) 8, .memRead (sp2 + 0x18#64) 8,
   .pc (a + 0x204#64), .memRead (sp2 + 0x50#64) 8, .memRead (sp2 + 0x58#64) 8] ++
  pcRangeEffects a 0x208 2 ++
  [.pc (a + 0x210#64), .memWrite (metaAddr + 0x18#64) 4,
   .pc (a + 0x214#64),
   .pc (a + 0x218#64), .branch false] ++
  pcRangeEffects a 0x21c 8 ++
  [.pc (a + 0x23c#64), .memRead (roDeb + 1#64) 1,
   .pc (a + 0x240#64), .memRead (sp2 + 0x20#64) 8, .memRead (sp2 + 0x28#64) 8,
   .pc (a + 0x244#64), .memRead (sp2 + 0x30#64) 8, .memRead (sp2 + 0x38#64) 8,
   .pc (a + 0x248#64), .memRead (sp2 + 0x40#64) 8, .memRead (sp2 + 0x48#64) 8,
   .pc (a + 0x24c#64), .memRead sp2 8, .memRead (sp2 + 8#64) 8,
   .pc (a + 0x250#64)]

/-- Deterministic CT trace delta for `__libc_malloc_impl` after `alloc_slot` returns
    (`+0x300` -> `__unlock` -> inlined `enframe` -> `ret`). -/
@[expose] public def libcMallocImplPostExclCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let lockAddr := pl.atomAddr malloc_lockAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let sc := mallocngSizeClass n
  let stride := mallocngStride sc
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  let offB := nextAllocOff n off
  let rawPtr := allocRawPtr group n off
  let rem := allocRem n off
  let sp1 := sp - 0x50#64
  [.pc (mi + 0x300#64),
   .pc (mi + 0x304#64), .branch false] ++
  pcRangeEffects mi 0x308 3 ++
  [.pc (mi + 0x314#64), .memRead (ctx + 0xc#64) 4,
   .pc (mi + 0x318#64), .memRead (ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)) 8,
   .pc (mi + 0x31c#64),
   .pc (mi + 0x19c#64),
   .pc (mi + 0x1a0#64)] ++
  unlockFastCtDelta pl lockAddr ++
  [.pc (mi + 0x1a4#64), .memRead (metaAddr + 0x20#64) 1,
   .pc (mi + 0x1a8#64),
   .pc (mi + 0x1ac#64), .branch true,
   .pc (mi + 0x32c#64), .memRead (metaAddr + 0x20#64) 2] ++
  pcRangeEffects mi 0x330 3 ++
  [.pc (mi + 0x33c#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2,
   .pc (mi + 0x340#64),
   .pc (mi + 0x344#64), .memRead (metaAddr + 0x10#64) 8] ++
  pcRangeEffects mi 0x348 8 ++
  [.pc (mi + 0x368#64), .memRead (start - 3#64) 1,
   .pc (mi + 0x36c#64), .branch false,
   .pc (mi + 0x370#64), .memRead (start - 2#64) 2] ++
  pcRangeEffects mi 0x374 2 ++
  [.pc (mi + 0x37c#64), .memRead (start - 4#64) 1,
   .pc (mi + 0x380#64), .branch true,
   .pc (mi + 0x390#64)] ++
  (if (off + 1#8).toNat ≤ (stride - 4 - n) / 16 then
     [.pc (mi + 0x394#64), .branch true]
   else
     [.pc (mi + 0x394#64), .branch false] ++
     pcRangeEffects mi 0x398 10 ++
     [.pc (mi + 0x3c0#64), .branch false]) ++
  (if offB = 0#8 then
     [.pc (mi + 0x3c4#64), .branch true]
   else
     [.pc (mi + 0x3c4#64), .branch false,
      .pc (mi + 0x3c8#64), .pc (mi + 0x3cc#64),
      .pc (mi + 0x3d0#64), .memWrite (start - 3#64) 1,
      .pc (mi + 0x3d4#64), .memWrite (start - 2#64) 2,
      .pc (mi + 0x3d8#64),
      .pc (mi + 0x3dc#64), .memWrite (rawPtr - 4#64) 1,
      .pc (mi + 0x3e0#64), .memRead (metaAddr + 0x10#64) 8,
      .pc (mi + 0x3e4#64)]) ++
  pcRangeEffects mi 0x3e8 2 ++
  [.pc (mi + 0x3f0#64), .memWrite (rawPtr - 3#64) 1] ++
  pcRangeEffects mi 0x3f4 2 ++
  [.pc (mi + 0x3fc#64), .memWrite (rawPtr - 2#64) 2,
   .pc (mi + 0x400#64),
   .pc (mi + 0x404#64), .branch false] ++
  pcRangeEffects mi 0x408 2 ++
  [.pc (mi + 0x410#64), .memWrite (rawPtr + BitVec.ofNat 64 n) 1] ++
  (if rem = 4 then
     [.pc (mi + 0x414#64), .branch true,
      .pc (mi + 0x44c#64), .memRead (rawPtr - 3#64) 1,
      .pc (mi + 0x450#64), .pc (mi + 0x454#64)]
   else
     [.pc (mi + 0x414#64), .branch false,
      .pc (mi + 0x418#64), .memWrite (slotEnd - 5#64) 1,
      .pc (mi + 0x41c#64),
      .pc (mi + 0x420#64), .memWrite (slotEnd - 4#64) 4,
      .pc (mi + 0x424#64), .memRead (rawPtr - 3#64) 1]) ++
  pcRangeEffects mi 0x428 2 ++
  [.pc (mi + 0x430#64), .memWrite (rawPtr - 3#64) 1,
   .pc (mi + 0x434#64), .memRead (sp1 + 0x10#64) 8, .memRead (sp1 + 0x18#64) 8,
   .pc (mi + 0x438#64), .memRead (sp1 + 0x20#64) 8, .memRead (sp1 + 0x28#64) 8,
   .pc (mi + 0x43c#64), .memRead (sp1 + 0x30#64) 8, .memRead (sp1 + 0x38#64) 8,
   .pc (mi + 0x440#64), .memRead (sp1 + 0x40#64) 8,
   .pc (mi + 0x444#64), .memRead sp1 8, .memRead (sp1 + 8#64) 8,
   .pc (mi + 0x448#64)]

/-- Combined post-excl CT trace delta (`alloc_slot + 0x1e0` -> `__unlock` -> `enframe` -> `ret`). -/
@[expose] public def mallocPostExclCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  allocSlotPostExclCtDelta pl metaAddr (mallocngSizeClass n) (sp - 0xb0#64) ++
  libcMallocImplPostExclCtDelta pl metaAddr group n off sp

/-! ## 3. Soundness Certificates (`noSvcEffects`, `ctTrace?`) -/

private theorem ctTrace?_lit_cons {e : Effect} {rest : List Effect}
    (he : ctEffect? e = some e) (hr : ctTrace? rest = some rest) :
    ctTrace? (e :: rest) = some (e :: rest) := by
  simp only [ctTrace?, List.mapM_cons, he, Option.bind_eq_bind, Option.bind_some]
  simp only [ctTrace?] at hr
  rw [hr]; rfl

private theorem noSvcEffects_nil_local : noSvcEffects [] := fun _ h => nomatch h

private theorem noSvcEffects_cons_pc (p : BitVec 64) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.pc p :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_br (b : Bool) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.branch b :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_mr (a : BitVec 64) (w : Nat) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.memRead a w :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_mw (a : BitVec 64) (w : Nat) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.memWrite a w :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem ctTrace?_nil_local : ctTrace? ([] : List Effect) = some [] := rfl

private theorem ctTrace?_cons_pc (p : BitVec 64) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.pc p :: es) = some (.pc p :: es) :=
  ctTrace?_lit_cons rfl h

private theorem ctTrace?_cons_br (b : Bool) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.branch b :: es) = some (.branch b :: es) :=
  ctTrace?_lit_cons rfl h

private theorem ctTrace?_cons_mr (a : BitVec 64) (w : Nat) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.memRead a w :: es) = some (.memRead a w :: es) :=
  ctTrace?_lit_cons rfl h

private theorem ctTrace?_cons_mw (a : BitVec 64) (w : Nat) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.memWrite a w :: es) = some (.memWrite a w :: es) :=
  ctTrace?_lit_cons rfl h

macro "solve_noSvc" : tactic =>
  `(tactic| repeat first
    | refine noSvcEffects_append ?_ ?_
    | refine noSvcEffects_cons_pc _ ?_
    | refine noSvcEffects_cons_br _ ?_
    | refine noSvcEffects_cons_mr _ _ ?_
    | refine noSvcEffects_cons_mw _ _ ?_
    | exact noSvcEffects_nil_local
    | split
    | exact noSvcEffects_pcRange _ _ _)

macro "solve_ctTrace" : tactic =>
  `(tactic| repeat first
    | refine ctTrace?_append_eq ?_ ?_
    | refine ctTrace?_cons_pc _ ?_
    | refine ctTrace?_cons_br _ ?_
    | refine ctTrace?_cons_mr _ _ ?_
    | refine ctTrace?_cons_mw _ _ ?_
    | exact ctTrace?_nil_local
    | split
    | exact ctTrace?_pcRange _ _ _)

public theorem libcMallocImplSizeClassCtDelta_noSvc (pl : LinkPlacement) (n : Nat) :
    noSvcEffects (libcMallocImplSizeClassCtDelta pl n) := by
  unfold libcMallocImplSizeClassCtDelta; dsimp only; solve_noSvc

public theorem libcMallocImplSizeClassCtDelta_ctTrace? (pl : LinkPlacement) (n : Nat) :
    ctTrace? (libcMallocImplSizeClassCtDelta pl n) =
      some (libcMallocImplSizeClassCtDelta pl n) := by
  unfold libcMallocImplSizeClassCtDelta; dsimp only; solve_ctTrace

public theorem allocSlotPreExclCtDelta_noSvc (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) :
    noSvcEffects (allocSlotPreExclCtDelta pl metaAddr group sc sp2) := by
  unfold allocSlotPreExclCtDelta; dsimp only; solve_noSvc

public theorem allocSlotPreExclCtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) :
    ctTrace? (allocSlotPreExclCtDelta pl metaAddr group sc sp2) =
      some (allocSlotPreExclCtDelta pl metaAddr group sc sp2) := by
  unfold allocSlotPreExclCtDelta; dsimp only; solve_ctTrace

public theorem mallocPreExclCtDelta_noSvc (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (sp : BitVec 64) :
    noSvcEffects (mallocPreExclCtDelta pl metaAddr group n sp) := by
  unfold mallocPreExclCtDelta libcMallocImplPreExclCtDelta; dsimp only
  refine noSvcEffects_cons_pc _ ?_
  repeat first
    | refine noSvcEffects_append ?_ ?_
    | refine noSvcEffects_cons_pc _ ?_
    | refine noSvcEffects_cons_br _ ?_
    | refine noSvcEffects_cons_mr _ _ ?_
    | refine noSvcEffects_cons_mw _ _ ?_
    | exact noSvcEffects_nil_local
    | exact noSvcEffects_pcRange _ _ _
    | exact libcMallocImplSizeClassCtDelta_noSvc _ _
    | exact allocSlotPreExclCtDelta_noSvc _ _ _ _ _

public theorem mallocPreExclCtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (sp : BitVec 64) :
    ctTrace? (mallocPreExclCtDelta pl metaAddr group n sp) =
      some (mallocPreExclCtDelta pl metaAddr group n sp) := by
  unfold mallocPreExclCtDelta libcMallocImplPreExclCtDelta; dsimp only
  refine ctTrace?_cons_pc _ ?_
  repeat first
    | refine ctTrace?_append_eq ?_ ?_
    | refine ctTrace?_cons_pc _ ?_
    | refine ctTrace?_cons_br _ ?_
    | refine ctTrace?_cons_mr _ _ ?_
    | refine ctTrace?_cons_mw _ _ ?_
    | exact ctTrace?_nil_local
    | exact ctTrace?_pcRange _ _ _
    | exact libcMallocImplSizeClassCtDelta_ctTrace? _ _
    | exact allocSlotPreExclCtDelta_ctTrace? _ _ _ _ _

public theorem allocSlotPostExclCtDelta_noSvc (pl : LinkPlacement)
    (metaAddr : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) :
    noSvcEffects (allocSlotPostExclCtDelta pl metaAddr sc sp2) := by
  unfold allocSlotPostExclCtDelta; dsimp only; solve_noSvc

public theorem allocSlotPostExclCtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr : BitVec 64) (sc : Fin 48) (sp2 : BitVec 64) :
    ctTrace? (allocSlotPostExclCtDelta pl metaAddr sc sp2) =
      some (allocSlotPostExclCtDelta pl metaAddr sc sp2) := by
  unfold allocSlotPostExclCtDelta; dsimp only; solve_ctTrace

public theorem mallocPostExclCtDelta_noSvc (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    noSvcEffects (mallocPostExclCtDelta pl metaAddr group n off sp) := by
  unfold mallocPostExclCtDelta libcMallocImplPostExclCtDelta; dsimp only
  refine noSvcEffects_append (allocSlotPostExclCtDelta_noSvc _ _ _ _) ?_
  repeat first
    | refine noSvcEffects_append ?_ ?_
    | refine noSvcEffects_cons_pc _ ?_
    | refine noSvcEffects_cons_br _ ?_
    | refine noSvcEffects_cons_mr _ _ ?_
    | refine noSvcEffects_cons_mw _ _ ?_
    | exact noSvcEffects_nil_local
    | split
    | exact noSvcEffects_pcRange _ _ _
    | exact unlockFastCtDelta_noSvc _ _

public theorem mallocPostExclCtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    ctTrace? (mallocPostExclCtDelta pl metaAddr group n off sp) =
      some (mallocPostExclCtDelta pl metaAddr group n off sp) := by
  unfold mallocPostExclCtDelta libcMallocImplPostExclCtDelta; dsimp only
  refine ctTrace?_append_eq (allocSlotPostExclCtDelta_ctTrace? _ _ _ _) ?_
  repeat first
    | refine ctTrace?_append_eq ?_ ?_
    | refine ctTrace?_cons_pc _ ?_
    | refine ctTrace?_cons_br _ ?_
    | refine ctTrace?_cons_mr _ _ ?_
    | refine ctTrace?_cons_mw _ _ ?_
    | exact ctTrace?_nil_local
    | split
    | exact ctTrace?_pcRange _ _ _
    | exact unlockFastCtDelta_ctTrace? _ _

end VerifiedLibraries.Mallocng.Proofs.Ct
