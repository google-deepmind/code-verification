/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.LivePoolBase
public import VerifiedLibraries.Mallocng.Proofs.Allzerop

import VerifiedLibraries.Mallocng.Proofs.LivePoolOps

/-!
# Existential Recycling Live-Occupancy Heap Interfaces (`VerifiedLibraries.Mallocng.Proofs.LivePoolCredit`)

Exports the drop-in existential recycling heap interfaces `LiveHeapIface` and `LiveCallocHeapIface`
along with their constructors (`mkLiveHeapIface`, `mkLiveCallocHeapIface`), `.bss` initialization
bridges, `HasBlockVaLimit`, and exact credit-conservation lemmas (`heap_after_alloc_free`,
`heap_after_alloc_grow_free`).

All heavy machine-code allocator proofs (`LivePoolOps`, `Malloc`, `Free`, `Realloc`, `Calloc`,
`AlignedAlloc`) are **privately** imported so downstream clients importing `LivePoolCredit` keep a
minimal `.olean` import cone while gaining access to:
- `LivePoolProfile` and verified presets across `.gib64` (up to `20 GiB` single alloc / `80 GiB`
  live / `1,700` live blocks), `.gib2` (up to `2 GiB - 8 KiB` single alloc / `50 GiB` live /
  `50,000` live blocks), `.mib256` (`256 MiB` single alloc / `450,000` live blocks), and `.mib64`
  (`64 MiB - 8 KiB` single alloc / `450,000` live blocks),
- `LiveHeapIface` (`malloc`, `__libc_malloc_impl`, `realloc` null + grow + full, `__libc_realloc`,
  `free` null + block + unified, `__libc_free`),
- `LiveCallocHeapIface` (adding full-range zero-filled `calloc`, `aligned_alloc`, `posix_memalign`),
- exact net-zero credit consumption on arbitrary finite or **infinite** alloc+free loops for both
  slotted (`< 131,052` B) and individual-`mmap` (`≥ 131,052` B) allocations.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Existential `LiveHeapIface` Bundle & Combinators -/

/-- Existential recycling heap interface hiding all internal `mallocng` state, atoms, and ghost
    tables behind `Ctx`, `Heap availBytes availBlocks`, `HeapCore`, and `Block`. -/
structure LiveHeapIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  HeapCore : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  maxSingleReq : Nat
  maxLiveBytes : Nat
  maxLiveBlocks : Nat
  heap_eq_errno_sep : ∀ availBytes availBlocks : Nat,
    Heap availBytes availBlocks = (ErrnoOwn ∗ HeapCore availBytes availBlocks)
  Heap_mono : ∀ {b1 b2 k1 k2 : Nat}, b2 ≤ b1 → k2 ≤ k1 → Heap b1 k1 ⊢ Heap b2 k2
  HeapCore_mono : ∀ {b1 b2 k1 k2 : Nat}, b2 ≤ b1 → k2 ≤ k1 → HeapCore b1 k1 ⊢ HeapCore b2 k2
  mallocStackNeed : Nat := 4880
  reallocStackNeed : Nat := 4960
  freeStackNeed : Nat := 1680
  mallocStackNeed_le : mallocStackNeed ≤ 8192
  reallocStackNeed_le : reallocStackNeed ≤ 8192
  freeStackNeed_le : freeStackNeed ≤ 4096
  malloc_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "malloc") Ctx
      (liveMallocSpec Heap Block maxSingleReq availBytes availBlocks mallocStackNeed)
  libc_malloc_impl_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") Ctx
      (liveMallocSpec Heap Block maxSingleReq availBytes availBlocks mallocStackNeed)
  realloc_null_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (liveReallocNullSpec Heap Block maxSingleReq availBytes availBlocks reallocStackNeed)
  libc_realloc_null_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (liveReallocNullSpec Heap Block maxSingleReq availBytes availBlocks reallocStackNeed)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq availBytes availBlocks : Nat),
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (liveReallocGrowSpec Heap Block maxSingleReq ptr bs oldReq availBytes availBlocks reallocStackNeed)
  libc_realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq availBytes availBlocks : Nat),
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (liveReallocGrowSpec Heap Block maxSingleReq ptr bs oldReq availBytes availBlocks reallocStackNeed)
  free_ok : ∀ refundBytes refundBlocks availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "free") Ctx
      (liveFreeSpec Heap Block refundBytes refundBlocks availBytes availBlocks freeStackNeed)
  libc_free_ok : ∀ refundBytes refundBlocks availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_free") Ctx
      (liveFreeSpec Heap Block refundBytes refundBlocks availBytes availBlocks freeStackNeed)

attribute [instance] LiveHeapIface.isPers

namespace LiveHeapIface

theorem malloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (liveMallocSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.mallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.malloc_ok availBytes availBlocks)

theorem libc_malloc_impl_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (liveMallocSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.mallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.libc_malloc_impl_ok availBytes availBlocks)

theorem realloc_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (liveReallocNullSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.realloc_null_ok availBytes availBlocks)

theorem realloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (liveReallocGrowSpec m.Heap m.Block m.maxSingleReq ptr bs oldReq availBytes availBlocks m.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.realloc_ok ptr bs oldReq availBytes availBlocks)

theorem realloc_full_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (liveReallocFullSpec m.Heap m.Block m.maxSingleReq ptr bs availBytes availBlocks m.reallocStackNeed) := by
  have hgrow := m.realloc_ok_in_ctx hctx ptr bs bs.length availBytes availBlocks
  refine hgrow.conseq (Nat.le_refl m.reallocStackNeed) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [liveReallocFullSpec, liveReallocGrowSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hnz, hlen, h1, hmax, hnet⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hnz, Nat.le_refl _, hlen, h1, hmax, hnet⟩ ?_
    simp only [Nat.sub_self, ptsToUninit_zero]; sep_frame
  · dsimp only [liveReallocFullSpec, liveReallocGrowSpec]; exact Entails.rfl

theorem free_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (refundBytes refundBlocks availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeSpec m.Heap m.Block refundBytes refundBlocks availBytes availBlocks m.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.free_ok refundBytes refundBlocks availBytes availBlocks)

theorem free_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeNullSpec m.Heap availBytes availBlocks m.freeStackNeed) := by
  have hfr := m.free_ok_in_ctx hctx 0 0 availBytes availBlocks
  refine hfr.conseq (Nat.le_refl m.freeStackNeed) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [liveFreeNullSpec, liveFreeSpec]
    refine pure_sepConj_elim_left fun hx0 => ?_
    refine Entails.trans (Q := m.Heap availBytes availBlocks ∗ ⌜rb.x0 = 0#64 ∧ 0 = 0 ∧ 0 = 0⌝) ?_
      (sepConj_mono_right _ (sepOr_intro_left _ _))
    exact Entails.trans (Q := ⌜rb.x0 = 0#64 ∧ 0 = 0 ∧ 0 = 0⌝ ∗ m.Heap availBytes availBlocks)
      (pure_sepConj_intro_left ⟨hx0, rfl, rfl⟩ Entails.rfl) (by sep_perm)
  · dsimp only [liveFreeNullSpec, liveFreeSpec]; simp only [Nat.add_zero]; exact Entails.rfl

theorem free_block_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeBlockSpec m.Heap m.Block ptr req availBytes availBlocks m.freeStackNeed) := by
  have hfr := m.free_ok_in_ctx hctx req 1 availBytes availBlocks
  refine hfr.conseq (Nat.le_refl m.freeStackNeed) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [liveFreeBlockSpec, liveFreeSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hnz⟩ => ?_
    rw [hx0]
    refine Entails.trans
      (Q := m.Heap availBytes availBlocks ∗
        (∃ₛ r, ⌜ptr ≠ 0#64 ∧ req = r ∧ 1 = 1⌝ ∗ ptsToUninit ptr r ∗ m.Block ptr r)) ?_
      (sepConj_mono_right _ (sepOr_intro_right _ _))
    refine Entails.trans (Q := m.Heap availBytes availBlocks ∗
        (⌜ptr ≠ 0#64 ∧ req = req ∧ 1 = 1⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req))
      (Entails.trans (Q := m.Heap availBytes availBlocks ∗ (ptsToUninit ptr req ∗ m.Block ptr req))
        (by sep_perm)
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hnz, rfl, rfl⟩ Entails.rfl)))
      (sepConj_mono_right _ (sepExists_intro
      (fun r => ⌜ptr ≠ 0#64 ∧ req = r ∧ 1 = 1⌝ ∗ ptsToUninit ptr r ∗ m.Block ptr r) req))
  · dsimp only [liveFreeBlockSpec, liveFreeSpec]; exact Entails.rfl

/-- Exact heap-predicate identity after one temporary alloc+free cycle (`malloc(req)` → `free(ptr)`),
    allowing infinite temporary allocation loops to carry a constant `m.Heap availBytes availBlocks`
    loop invariant. -/
theorem heap_after_alloc_free {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {req availBytes availBlocks : Nat}
    (hb : req ≤ availBytes) (hk : 1 ≤ availBlocks) :
    m.Heap (availBytes - req + req) (availBlocks - 1 + 1) = m.Heap availBytes availBlocks := by
  obtain ⟨h1, h2⟩ := live_alloc_free_cycle_eq hb hk
  rw [h1, h2]

/-- Exact heap-predicate identity after one temporary alloc+grow+free cycle
    (`malloc(oldReq)` → `realloc(newReq)` → `free(newPtr)`). -/
theorem heap_after_alloc_grow_free {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {oldReq newReq availBytes availBlocks : Nat}
    (hold : oldReq ≤ availBytes) (hgrow : oldReq ≤ newReq)
    (hnet : newReq - oldReq ≤ availBytes - oldReq) (hk : 1 ≤ availBlocks) :
    m.Heap ((availBytes - oldReq + oldReq - newReq) + newReq) (availBlocks - 1 + 1) =
      m.Heap availBytes availBlocks := by
  obtain ⟨h1, h2⟩ := live_realloc_free_cycle_eq hold hgrow hnet hk
  rw [h1, h2]

theorem reclaim_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hlen : bs.length = req) :
    (ptsTo ptr .full bs ∗ m.Block ptr req) ⊢ |==> (ptsToUninit ptr req ∗ m.Block ptr req) := by
  subst hlen
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) (bupd_frame_r _ _)

theorem reclaim_vec_prefix {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hle : bs.length ≤ req) (hbound : req ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗ m.Block ptr req) ⊢
      |==> (ptsToUninit ptr req ∗ m.Block ptr req) := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans (Q := (ptsToUninit ptr bs.length ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length)) ∗ m.Block ptr req)
    (by sep_perm) ?_
  have hjoin := ptsToUninit_add (addr := ptr) (m := bs.length) (n := req - bs.length) (by omega)
  rw [Nat.add_sub_of_le hle] at hjoin
  exact sepConj_mono_left _ (Entails.of_eq hjoin.symm)

theorem split_errno {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) (availBytes availBlocks : Nat) :
    m.Heap availBytes availBlocks ⊢ (ErrnoOwn ∗ m.HeapCore availBytes availBlocks) :=
  Entails.of_eq (m.heap_eq_errno_sep availBytes availBlocks)

theorem join_errno {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) (availBytes availBlocks : Nat) :
    (ErrnoOwn ∗ m.HeapCore availBytes availBlocks) ⊢ m.Heap availBytes availBlocks :=
  Entails.of_eq (m.heap_eq_errno_sep availBytes availBlocks).symm

/-- Predicate asserting every `m.Block ptr req` paired with `m.HeapCore` lies below `USER_VA_LIMIT`. -/
@[expose] def HasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) : Prop :=
  ∀ (ptr : BitVec 64) (req availBytes availBlocks : Nat),
    (m.Block ptr req ∗ m.HeapCore availBytes availBlocks) ⊢ ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝

/-- Widens `m.Ctx` to `m.Ctx ∗ extraCtx` while keeping `Heap`, `HeapCore`, and `Block` unchanged. -/
def withCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveHeapIface onExit pl) (extraCtx : SepProp) [SepPersistent extraCtx] :
    LiveHeapIface onExit pl where
  Ctx := m.Ctx ∗ extraCtx
  Heap := m.Heap
  HeapCore := m.HeapCore
  Block := m.Block
  maxSingleReq := m.maxSingleReq
  maxLiveBytes := m.maxLiveBytes
  maxLiveBlocks := m.maxLiveBlocks
  heap_eq_errno_sep := m.heap_eq_errno_sep
  Heap_mono := m.Heap_mono
  HeapCore_mono := m.HeapCore_mono
  mallocStackNeed := m.mallocStackNeed
  reallocStackNeed := m.reallocStackNeed
  freeStackNeed := m.freeStackNeed
  mallocStackNeed_le := m.mallocStackNeed_le
  reallocStackNeed_le := m.reallocStackNeed_le
  freeStackNeed_le := m.freeStackNeed_le
  malloc_ok := fun b k => AbiCallOk.mono_ctx (by sep_frame) (m.malloc_ok b k)
  libc_malloc_impl_ok := fun b k => AbiCallOk.mono_ctx (by sep_frame) (m.libc_malloc_impl_ok b k)
  realloc_null_ok := fun b k => AbiCallOk.mono_ctx (by sep_frame) (m.realloc_null_ok b k)
  libc_realloc_null_ok := fun b k => AbiCallOk.mono_ctx (by sep_frame) (m.libc_realloc_null_ok b k)
  realloc_ok := fun p bs r b k => AbiCallOk.mono_ctx (by sep_frame) (m.realloc_ok p bs r b k)
  libc_realloc_ok := fun p bs r b k => AbiCallOk.mono_ctx (by sep_frame) (m.libc_realloc_ok p bs r b k)
  free_ok := fun rb rk b k => AbiCallOk.mono_ctx (by sep_frame) (m.free_ok rb rk b k)
  libc_free_ok := fun rb rk b k => AbiCallOk.mono_ctx (by sep_frame) (m.libc_free_ok rb rk b k)

end LiveHeapIface

/-! ## 2. Extended `LiveCallocHeapIface` Bundle (`calloc` + `aligned_alloc` + `posix_memalign`) -/

/-- Extended existential recycling heap interface adding full-range zero-filled `calloc`,
    `aligned_alloc`, and `posix_memalign`. -/
structure LiveCallocHeapIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    extends LiveHeapIface onExit pl where
  callocStackNeed : Nat := 4928
  alignedAllocStackNeed : Nat := 4912
  posixMemalignStackNeed : Nat := 4944
  calloc_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "calloc") Ctx
      (liveCallocSpec Heap Block maxSingleReq availBytes availBlocks callocStackNeed)
  aligned_alloc_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
      (liveAlignedAllocSpec Heap Block maxSingleReq availBytes availBlocks alignedAllocStackNeed)
  posix_memalign_uninit_ok : ∀ availBytes availBlocks : Nat,
    AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
      (livePosixMemalignUninitSpec Heap Block maxSingleReq availBytes availBlocks posixMemalignStackNeed)
  posix_memalign_ok : ∀ (oldVal : BitVec 64) (availBytes availBlocks : Nat),
    AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
      (livePosixMemalignSpec Heap Block maxSingleReq oldVal availBytes availBlocks posixMemalignStackNeed)

namespace LiveCallocHeapIface

theorem calloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveCallocHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (liveCallocSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.callocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.calloc_ok availBytes availBlocks)

theorem aligned_alloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveCallocHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (liveAlignedAllocSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.alignedAllocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.aligned_alloc_ok availBytes availBlocks)

theorem posix_memalign_uninit_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveCallocHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (livePosixMemalignUninitSpec m.Heap m.Block m.maxSingleReq availBytes availBlocks m.posixMemalignStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.posix_memalign_uninit_ok availBytes availBlocks)

theorem posix_memalign_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : LiveCallocHeapIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (oldVal : BitVec 64) (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (livePosixMemalignSpec m.Heap m.Block m.maxSingleReq oldVal availBytes availBlocks m.posixMemalignStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.posix_memalign_ok oldVal availBytes availBlocks)

end LiveCallocHeapIface

/-! ## 3. Concrete Constructors, Linking Context Bridges, & `.bss` Initialization -/

/-- Constructs a `LiveHeapIface` backed by `LivePool p γ pl` at any verified `p : LivePoolProfile`. -/
def mkLiveHeapIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) : LiveHeapIface onExit pl where
  Ctx := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  Heap := LivePool p γ pl
  HeapCore := LivePoolCore p γ pl
  Block := MallocngBlock γ
  maxSingleReq := p.cfg.maxSingleReq
  maxLiveBytes := p.cfg.maxLiveBytes
  maxLiveBlocks := p.cfg.maxLiveBlocks
  heap_eq_errno_sep := LivePool_eq_errno_sep p γ pl
  Heap_mono := LivePool_mono
  HeapCore_mono := LivePoolCore_mono
  mallocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  mallocStackNeed_le := by decide
  reallocStackNeed_le := by decide
  freeStackNeed_le := by decide
  malloc_ok := malloc_livePool_sym_ok hpl deps Entails.rfl
  libc_malloc_impl_ok := libc_malloc_impl_livePool_sym_ok hpl deps Entails.rfl
  realloc_null_ok := realloc_null_livePool_sym_ok hpl deps Entails.rfl
  libc_realloc_null_ok := libc_realloc_null_livePool_sym_ok hpl deps Entails.rfl
  realloc_ok := realloc_grow_livePool_sym_ok hpl deps Entails.rfl
  libc_realloc_ok := libc_realloc_grow_livePool_sym_ok hpl deps Entails.rfl
  free_ok := free_livePool_sym_ok hpl deps Entails.rfl
  libc_free_ok := libc_free_livePool_sym_ok hpl deps Entails.rfl

/-- Constructs a `LiveCallocHeapIface` backed by `LivePool p γ pl` (full `malloc`, `free`,
    `realloc`, full-range zero-filled `calloc`, `aligned_alloc`, and `posix_memalign`). -/
def mkLiveCallocHeapIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec)
    (γ : GName) : LiveCallocHeapIface onExit pl :=
  let fullCtx : SepProp :=
    MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
    MallocngExtCodeCtx pl ∗ extraCtx
  have hctx_m : fullCtx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := by
    dsimp only [fullCtx]; sep_frame
  have hcode_az : fullCtx ⊢ CodeAtomLoaded malloc_allzeropAtom pl := by
    dsimp only [fullCtx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_cal : fullCtx ⊢ CodeAtomLoaded callocAtom pl := by
    dsimp only [fullCtx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_aa : fullCtx ⊢ CodeAtomLoaded aligned_allocAtom pl := by
    dsimp only [fullCtx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_pm : fullCtx ⊢ CodeAtomLoaded posix_memalignAtom pl := by
    dsimp only [fullCtx]; unfold MallocngExtCodeCtx; sep_frame
  have hms : AbiCallOk onExit (pl.symAddr "memset") fullCtx memsetUninitSpec :=
    AbiCallOk.mono_ctx (by dsimp only [fullCtx]; sep_frame) hmemset
  { Ctx := fullCtx
    Heap := LivePool p γ pl
    HeapCore := LivePoolCore p γ pl
    Block := MallocngBlock γ
    maxSingleReq := p.cfg.maxSingleReq
    maxLiveBytes := p.cfg.maxLiveBytes
    maxLiveBlocks := p.cfg.maxLiveBlocks
    heap_eq_errno_sep := LivePool_eq_errno_sep p γ pl
    Heap_mono := LivePool_mono
    HeapCore_mono := LivePoolCore_mono
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := malloc_livePool_sym_ok hpl deps hctx_m
    libc_malloc_impl_ok := libc_malloc_impl_livePool_sym_ok hpl deps hctx_m
    realloc_null_ok := realloc_null_livePool_sym_ok hpl deps hctx_m
    libc_realloc_null_ok := libc_realloc_null_livePool_sym_ok hpl deps hctx_m
    realloc_ok := realloc_grow_livePool_sym_ok hpl deps hctx_m
    libc_realloc_ok := libc_realloc_grow_livePool_sym_ok hpl deps hctx_m
    free_ok := free_livePool_sym_ok hpl deps hctx_m
    libc_free_ok := libc_free_livePool_sym_ok hpl deps hctx_m
    callocStackNeed := 4928
    alignedAllocStackNeed := 4912
    posixMemalignStackNeed := 4944
    calloc_ok := calloc_livePool_sym_ok hpl hplExt deps hctx_m hcode_cal hcode_az hms
    aligned_alloc_ok := aligned_alloc_livePool_sym_ok hpl hplExt deps hctx_m hcode_aa
    posix_memalign_uninit_ok := posix_memalign_uninit_livePool_sym_ok hpl hplExt deps hctx_m hcode_aa hcode_pm
    posix_memalign_ok := posix_memalign_livePool_sym_ok hpl hplExt deps hctx_m hcode_aa hcode_pm }

@[simp] theorem mkLiveHeapIface_maxSingleReq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).maxSingleReq =
      p.cfg.maxSingleReq := by dsimp only [mkLiveHeapIface]

@[simp] theorem mkLiveHeapIface_maxLiveBytes {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).maxLiveBytes =
      p.cfg.maxLiveBytes := by dsimp only [mkLiveHeapIface]

@[simp] theorem mkLiveHeapIface_maxLiveBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).maxLiveBlocks =
      p.cfg.maxLiveBlocks := by dsimp only [mkLiveHeapIface]

@[simp] theorem mkLiveCallocHeapIface_maxSingleReq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec) (γ : GName) :
    (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).maxSingleReq =
      p.cfg.maxSingleReq := by dsimp only [mkLiveCallocHeapIface]

@[simp] theorem mkLiveCallocHeapIface_maxLiveBytes {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec) (γ : GName) :
    (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).maxLiveBytes =
      p.cfg.maxLiveBytes := by dsimp only [mkLiveCallocHeapIface]

@[simp] theorem mkLiveCallocHeapIface_maxLiveBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec) (γ : GName) :
    (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).maxLiveBlocks =
      p.cfg.maxLiveBlocks := by dsimp only [mkLiveCallocHeapIface]

theorem mkLiveHeapIface_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      deps.Ctx) ⊢
      (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := by
  dsimp only [mkLiveHeapIface]
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

theorem mkLiveCallocHeapIface_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec) (γ : GName) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      deps.Ctx ∗ MallocngExtCodeCtx pl ∗ extraCtx) ⊢
      (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).Ctx := by
  dsimp only [mkLiveCallocHeapIface]
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

theorem mkLiveHeapIface_init_heapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).HeapCore
          p.cfg.maxLiveBytes p.cfg.maxLiveBlocks :=
  LivePoolCore_init p pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo

theorem mkLiveHeapIface_init_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗ MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).Heap
          p.cfg.maxLiveBytes p.cfg.maxLiveBlocks :=
  LivePool_init p pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo

theorem mkLiveCallocHeapIface_init_heapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).HeapCore
          p.cfg.maxLiveBytes p.cfg.maxLiveBlocks :=
  LivePoolCore_init p pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo

theorem mkLiveCallocHeapIface_init_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗ MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).Heap
          p.cfg.maxLiveBytes p.cfg.maxLiveBlocks :=
  LivePool_init p pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo

theorem mkLiveHeapIface_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) :
    (mkLiveHeapIface p hpl deps auxvPtr pairs randPtr rand16 secureByte γ).HasBlockVaLimit :=
  fun _ _ _ _ => mallocngBlock_livePoolCore_vaLimit

theorem mkLiveCallocHeapIface_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (p : LivePoolProfile) (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (extraCtx : SepProp) [SepPersistent extraCtx]
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") extraCtx memsetUninitSpec)
    (γ : GName) :
    (mkLiveCallocHeapIface p hpl hplExt deps auxvPtr pairs randPtr rand16 secureByte extraCtx hmemset γ).toLiveHeapIface.HasBlockVaLimit :=
  fun _ _ _ _ => mallocngBlock_livePoolCore_vaLimit

end VerifiedLibraries.Mallocng
