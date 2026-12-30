/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
public import VerifiedLibraries.MallocngX86.Proofs.Iface

/-!
# Turnkey Ghost Block, Link, Context, & Dependency Definitions (`TurnkeyDefs`)

Lightweight core structures (`X86GhostNatMapOps`, `MallocngX86Block`, `MallocngX86CoreLinkHyps`,
`MallocngX86CoreTurnkeyCtx`, `MallocngX86CoreTurnkeyDeps`) factored out of `Turnkey.lean` so
`TablePoolStep.lean` compiles in parallel with `Turnkey.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (VaGranularity)
open ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-- Canonical authoritative `Nat → Option (List (BitVec 8))` ghost-map operations over `X86.SepProp`
    (re-exported from `ProofLib.X86.Logic.Core`, instantiated canonically by `X86.ghostNatMapOps`). -/
public abbrev X86GhostNatMapOps := X86.GhostNatMapOps

/-- Per-allocation metadata token backed by `ghost.frag γ aid .full (Pure.encodeBlockInfo info)`,
    strictly separated from the caller's byte payload `X86.ptsToUninit ptr req`. -/
@[expose] public def MallocngX86Block (ghost : X86GhostNatMapOps := X86.ghostNatMapOps)
    (γ : ghost.GName) (ptr : BitVec 64) (req : Nat) : X86.SepProp :=
  ∃ₛ (aid : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
    ghost.frag γ aid .full (Pure.encodeBlockInfo info)

/-- Minimal non-weak relocation target obligations for linking the core x86-64 `mallocng` cluster
    (`malloc`, `__libc_malloc_impl`, `__malloc_alloc_meta`, `alloc_slot`, `free`, `__libc_free`,
    `nontrivial_free`, `realloc`, `__libc_realloc` — zero `calloc`/`aligned_alloc`/
    `malloc_usable_size`/`__malloc_allzerop`/`__malloc_replaced`/`memset` obligations). -/
public structure MallocngX86CoreLinkHyps (pl : LinkPlacement) : Prop where
  ndef_ctx : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false
  ndef_sc : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false
  ndef_libc : pl.isUndefWeakTarget (.sym "__libc" false) = false
  ndef_lockData : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false
  ndef_lockFn : pl.isUndefWeakTarget (.sym "__lock" false) = false
  ndef_unlock : pl.isUndefWeakTarget (.sym "__unlock" false) = false
  ndef_errno : pl.isUndefWeakTarget (.sym "___errno_location" false) = false
  ndef_mmap : pl.isUndefWeakTarget (.sym "__mmap" false) = false
  ndef_mprotect : pl.isUndefWeakTarget (.sym "mprotect" false) = false
  ndef_munmap : pl.isUndefWeakTarget (.sym "munmap" false) = false
  ndef_mremap : pl.isUndefWeakTarget (.sym "__mremap" false) = false
  ndef_memcpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  ndef_implWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false
  ndef_ntf : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false
  ndef_allocSlot : pl.isUndefWeakTarget (.atom alloc_slotAtomId 0) = false
  ndef_db3108 : pl.isUndefWeakTarget (.atom debruijn32_3108AtomId 0) = false
  ndef_db3475 : pl.isUndefWeakTarget (.atom debruijn32_3475AtomId 0) = false
  ndef_smallTab : pl.isUndefWeakTarget (.atom small_cnt_tabAtomId 0) = false
  ndef_medTab : pl.isUndefWeakTarget (.atom med_cnt_tabAtomId 0) = false

/-- Persistent core code, `.rodata`, `__libc`/`auxv`, TLS `fs_base`, and external runtime
    dependency context for core-only turnkey `MallocngX86` (zero `libc_mallocAtom`,
    `callocAtom`, `aligned_allocAtom`, `malloc_usable_sizeAtom`, `__malloc_allzerop`, or
    `__malloc_replaced`). -/
@[expose] public def MallocngX86CoreTurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) : X86.SepProp :=
  MallocngX86CoreLoadedAtoms pl ∗
  MallocngX86RodataLoadedAtoms pl ∗
  MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
  tlsRes (some tp) ∗
  depsCtx

public instance sepPersistent_mallocngX86CoreTurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) [X86.SepPersistent depsCtx] :
    X86.SepPersistent
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx) := by
  unfold MallocngX86CoreTurnkeyCtx tlsRes
  infer_instance

/-- Minimal external runtime dependencies needed to close the core `malloc` / `free` / `realloc`
    cluster (7 runtime symbols: `mmap`, `mprotect`, `munmap`, `mremap`, `memcpy`,
    `__errno_location`, and single-threaded `__unlock` — zero `memset`, `madvise`, or
    `getauxval` obligations). -/
public structure MallocngX86CoreTurnkeyDeps (vg : VaGranularity) (cfg : X86.RunCfg)
    (pl : LinkPlacement) (tp : BitVec 64) where
  Ctx : X86.SepProp
  ctx_pers : X86.SepPersistent Ctx
  mmap_anon_rw_zero_vma : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonRwZeroVmaFnSpecAt vg len)
  mmap_anon_protNone : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonProtNoneFnSpecAt vg len)
  mmap_fixed_protNone : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapFixedProtNoneFnSpec addr len Preg refund)
  mprotect_protNone_to_uninit : ∀ addr len,
    FnSpecAt cfg (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitFnSpec addr len)
  munmap_vma_exact : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "munmap") Ctx (munmapVmaExactFnSpecAt vg addr len Preg refund)
  mremap_maymove_vma : ∀ oldAddr oldSize newSize bs,
    FnSpecAt cfg (pl.symAddr "mremap") Ctx (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize bs)
  memcpy_ok : ∀ dst src qSrc srcBs dstOld,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyFnSpec dst src qSrc srcBs dstOld)
  memcpy_uninit_ok : ∀ dst src qSrc srcBs,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyUninitFnSpec dst src qSrc srcBs)
  errno_location_ok :
    FnSpecAt cfg (pl.symAddr "__errno_location") Ctx (errnoLocationFnSpec tp)
  unlockStack : Nat
  unlock_sysv6 :
    FnSpecAt cfg (pl.symAddr "__unlock") Ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack)
  unlock_ret2 :
    FnSpecAt cfg (pl.symAddr "__unlock") Ctx
      { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) unlockStack with tls := some tp }

attribute [instance] MallocngX86CoreTurnkeyDeps.ctx_pers

end VerifiedLibraries.MallocngX86
