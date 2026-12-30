# Verified `mallocng` Allocator Library (x86-64, Experimental)

> [!WARNING]
> **Experimental:** Linux x86-64 (`EM_X86_64`) support across [`X86/`](../../X86/README.md), [`ProofLib/X86/`](../../ProofLib/X86/README.md), and `VerifiedLibraries/*X86/` is **experimental** and excluded from external release exports. AArch64 remains the primary supported target.

Formal machine-code verification of musl's `mallocng` allocator compiled for static Linux x86-64 (`x86_64-linux-musl`) over ProofLib V5 (`ProofLib.X86`).

## Trust Model & Interfaces

- All proofs in `VerifiedLibraries/MallocngX86/Proofs/` are untrusted (`Role::Proof`); whole-binary theorems compose them against frozen ELF binaries and `X86.Trusted` semantics.
- `VerifiedLibraries/MallocngX86/Proofs/Iface.lean` defines the split allocator interfaces:
  - `MallocngX86CoreIface`: `malloc`, `free`, `calloc`, `realloc`, `malloc_usable_size`
  - `MallocngX86Iface`: extends core with `aligned_alloc` and `posix_memalign`
- `VerifiedLibraries/MallocngX86/Proofs/Turnkey.lean` assembles both `mkMallocngX86CoreIface` and `mkMallocngX86Iface` over an abstract `pl : LinkPlacement`.
- `VerifiedLibraries/MallocngX86/Proofs/HeapP.lean` and `TablePool*.lean` provide granularity-parameterized (`VaGranularity`, e.g., `.gib64` and `.mib512`) open-step `HeapStatePred` contracts and an amortized SwissTable pool (`TablePool`, supporting 16-byte SSE2 control groups `17 * 2^k + 16`).

## Preconditions & Scope Notes

### `aligned_alloc` Alignment Precondition (`align <= 16`)
- `VerifiedLibraries/MallocngX86/Proofs/AlignedAlloc.lean` (`alignedAllocSmallOpenFnSpec` / `aligned_alloc_small_open_fnSpecAt`) verifies the fast-path `aligned_alloc(align, len)` contract under the explicit precondition `align ≤ Pure.UNIT` (`align ≤ 16`, power-of-two `align ∈ {1, 2, 4, 8, 16}`), where musl's `aligned_alloc` delegates directly to `__libc_malloc_impl(len)` because every `mallocng` allocation is already `Pure.UNIT` (16-byte) aligned.
- Over-aligned requests (`align > 16`, i.e., musl's slack-overallocation and header-relocation branch in `aligned_alloc`) are not covered by `aligned_alloc_small_open_fnSpecAt` and require extending `AlignedAlloc.lean` if a caller requests alignment greater than 16 bytes.

### General Allocator Preconditions
- **Single-threaded / unlocked**: proofs assume `__libc.threaded = 0` (`rdlock`/`wrlock` take the uncontended fast path).
- **Explicit physical memory & VA-slot budgets**: every open-step and turnkey contract tracks physical memory (`physAvail`, capped at `X86_MAX_HEAP_PHYS_INIT = 120 GiB` for 47-bit Linux x86-64 user VA) and VA-slot tokens (`slotsAvail` at the chosen `VaGranularity`), guaranteeing OOM-free execution whenever the caller supplies sufficient budget.

## Module Map

| Module(s) | Role |
|---|---|
| `Spec.lean`, `HeapInv.lean`, `HeapOps.lean`, `Deps.lean` | Heap representation invariant (`UnlockedHeapInv`, `MallocngHeapInv`), `meta`/`group` separation predicates, and syscall/libc dependency specs |
| `HeapP.lean` | `VaGranularity`-parameterized `MallocngX86HeapPAt`, `HeapStatePred`, `metaShiftGuardAt`, `AllocSlotExtraPost`, `SlottedOpenStepAt`, `Mmap63OpenStepAt`, `FreeBlockOpenPost`, and `Realloc*StepAt` |
| `AllocMetaSteps.lean`, `AllocMetaSlow.lean`, `AllocMeta.lean` | `__malloc_alloc_meta` (fast ring/avail + slow `brk`/`mmap`/`mprotect` refill with exact `4096`-byte `AllocMetaStepOutcome` and `hMetaVma`) |
| `AllocSlotBase.lean`, `AllocSlotActive.lean`, `AllocSlotMmap.lean`, `AllocSlotNested.lean`, `AllocSlot.lean` | `alloc_slot` (active ring, fresh mmap group, recursive nested group, `fastSmall` & standard open-step modes) |
| `MallocImplEnframe.lean`, `MallocImpl.lean` | `__libc_malloc_impl` (slotted, individual-`mmap`, zero-size, and combined `HeapP` open-step contracts) |
| `FreeImpl.lean`, `NontrivialFree{Base,Helpers,Ring,}.lean` | `__libc_free` and `nontrivial_free` (fast slot mark, ring enqueue/activate, nested & mmap unmap with full `unmapPages` phys + VA-slot refund) |
| `ReallocBase.lean`, `ReallocMremap.lean`, `ReallocImpl.lean` | `__libc_realloc` (NULL delegation, in-place slack growth, `mremap` growth, and `P → Q → R` `malloc + memcpy + free` fallback) |
| `Calloc.lean`, `UsableSize.lean`, `AlignedAlloc.lean`, `PosixMemalign.lean`, `Allzerop.lean`, `Donate.lean`, `Atfork.lean`, `Leaves.lean` | Auxiliary libc allocator entry points (`aligned_alloc` verified for `align ≤ 16`) |
| `Iface.lean`, `Turnkey.lean` | Compositional `MallocngX86CoreIface` / `MallocngX86Iface` constructors |
| `TablePoolBase.lean`, `TablePoolStep.lean`, `TablePool.lean` | Amortized SwissTable pool (`IsSwissTableReq16` / `tableAllocCost16`), staged startup (`PoolInitHeap`), and one-shot `Stdout` borrow |
