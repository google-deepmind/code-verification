/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.AllocShims -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Poly -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.Top

/-!
# Shared `.gib2` Pool Shims & Tight `DeserHeap0` Allocator Contracts (`Spqr.PoolAlloc3a`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `PoolAlloc3a1` and proves `0-sorry` `rust_alloc` and `rust_realloc` contracts on
`DeserHeap0` charging `(tightPoolPhys, tightPoolSlots6400)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3a

export LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  tightPoolPhys tightPoolSlots6400 tightPoolPhys_mono_slotted
  tightPoolPhys_le_of_le524288 tightPoolSlots6400_le_12928
)

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails GName Dfrac AbiSpec AbiCallOk VaGranularity
  regsOwn StackBelow Reaches ptsTo ptsToUninit
  sepConj_elim_left sepConj_mono_right pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngDepsIfaceAt MallocngBlock MallocngHeapPAt ReallocMremapReqStepAt
  Gib2IfacePred maxMallocReqAt maxMallocReqAt_gib2 maxMmapSlotReqAt_gib2
  mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt
  mkMallocngIfaceGib2 freeBlockBudgetSpec reallocGrowSpec
  mallocOpenPoolStepSpecAt mallocReqStepSpec freeBlockStepSpec reallocGrowReqStepSpecAt
  malloc_open_pool_step_sym_ok_at libc_malloc_impl_req_pq_sym_ok_at
  libc_free_block_pq_sym_ok_at realloc_grow_req_pqr_sym_ok_at
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
  reallocPhysCost reallocSlotsCost mmapAllocPageBytes
)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpy_uninit_sym_ok
  memsetUninitSpec memmoveInBufSpec
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSym rdlAllocSpec
  rustDeallocSym rustReallocSym rdlReallocSym rdlReallocGrowSpec
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  rust_alloc_shim_tail_jump26_sym_ok
)
open LibsignalBinary.Generated.Runtime (
  rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlReallocSpec unifiedRdlDeallocSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (mallocngHeapP_rebudget gib2IfacePred_slot_bound)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq_with_pre)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (
  DeserPoolBPred DeserReallocPre DeserReallocPost deserReallocPost_shiftMono
  deserPoolPred_pe_se_floor deserPoolPred_mono deserPoolPred_free_floor deserPoolPred_inplace_req
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 mkDeserPoolIface deserPool_ctx_atoms
)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.PolyBase (SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Top (mkMallocngIfaceGib2_heap_le_max)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv exit_spqrSharedPool rust_dealloc_deserHeap0_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  mallocCost_le_floor_add_tight deserPoolPred_alloc_tight_slotted
  deserPoolPred_alloc_tight_mmap deserPoolPred_mremap_tight_req
)

/-! ## 1. Shared Context Projections & `SpqrPoolEnv` Allocator Shims -/

theorem spqrFull_to_poly {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ PolyLoadedCtx pl :=
  Entails.trans hctx (by unfold SpqrFullLoadedCtx; sep_cancel)

theorem env_shim_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt

theorem env_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) := by
  have hmc : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  exact AbiCallOk.mono_ctx hmc (memcpy_uninit_sym_ok dq srcBs env.hplR.sym_memcpy)

theorem env_alloc_lend_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa : Nat) :
    let m := env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa 4880) := by
  have h := rust_alloc_in_runtime_ctx
    (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
    pa sa env.hplR env.hrt
    (env.hmLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
  have hsn :
      (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).mallocStackNeed =
      4880 := by
    unfold SpqrPoolEnv.mLend mkDeserPoolIface; rfl
  rwa [hsn] at h

theorem env_dealloc_lend_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (ptr : BitVec 64) (req pa sa : Nat) :
    let m := env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa 1680) := by
  have h := rust_dealloc_block_in_runtime_ctx
    (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
    ptr req pa sa env.hplR env.hrt
    (env.hmLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
  have hsn :
      (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).freeStackNeed =
      1680 := by
    unfold SpqrPoolEnv.mLend mkDeserPoolIface; rfl
  rwa [hsn] at h

theorem env_realloc_lend_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    let m := env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq pa sa 4960) := by
  have h := rust_realloc_in_runtime_ctx
    (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
    ptr bs oldReq pa sa env.hplR env.hrt
    (env.hmLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
  have hsn :
      (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).reallocStackNeed =
      4960 := by
    unfold SpqrPoolEnv.mLend mkDeserPoolIface; rfl
  rw [hsn, show Nat.max 64 4960 = 4960 by decide] at h
  exact h

/-- Constructs `SpqrPolyExtDeps` for `env.mLend` (including `env.mShared` at `0 0 0 0`). -/
theorem mk_poly_ext_deps_lend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) :
    SpqrPolyExtDeps onExit pl ctx
      (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
      4880 1680 4960 where
  shim_ok := env_shim_ok env
  alloc_ok pa sa :=
    env_alloc_lend_ok env gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa
  dealloc_ok ptr req pa sa :=
    env_dealloc_lend_ok env gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 ptr req pa sa
  realloc_ok ptr bs oldReq pa sa :=
    env_realloc_lend_ok env gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 ptr bs oldReq pa sa
  memset_ok := hmemset
  memcpy_ok dq srcBs := env_memcpy_ok env dq srcBs
  memmove_ok := hmemmove

/-- Constructs `SpqrPolyExtDeps` directly on `env.mShared`. -/
theorem mk_poly_ext_deps_shared {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) :
    SpqrPolyExtDeps onExit pl ctx (env.mShared gid0 ma0 m0 paFloor saFloor) 4880 1680 4960 :=
  mk_poly_ext_deps_lend env gid0 ma0 m0 paFloor saFloor 0 0 0 0 hmemset hmemmove

theorem mShared_heap_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ := by
  refine Entails.trans (exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa sa) ?_
  refine Entails.trans
    (mkMallocngIfaceGib2_heap_le_max env.hplM env.muslDeps env.auxvPtr env.pairs
      env.randPtr env.rand16 env.secureByte γ (paFloor + pa) (saFloor + sa)) ?_
  exact pure_elim fun _ => pure_intro (by omega)

/-! ## 2. Tight `rust_alloc` & `rust_realloc` Contracts on `DeserHeap0` -/

theorem malloc_deserHeap0_tight_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hp_rem : tightPoolPhys req ≤ remPhys) (hs_rem : tightPoolSlots6400 req ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = req)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - tightPoolPhys req) (remSlots6400 - tightPoolSlots6400 req))
        (MallocngBlock γ) 4880) := by
  let P0 := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400)
  let Q0 := DeserPoolBPred gid0 ma0 m0 0 0
    (paFloor + (remPhys - tightPoolPhys req)) (6400 * saFloor + (remSlots6400 - tightPoolSlots6400 req))
  refine malloc_open_pool_step_sym_ok_at (vg := .gib2) (P := P0) (Q := Q0)
    (reqCond := (· = req)) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm ?_ ?_ ?_
    (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
  · intro st pe se r hr1 _ hreq_eq _ hP
    subst hreq_eq
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_tight hr1
    exact ⟨by omega, by omega⟩
  · intro st st'' pe se r physRem slotsRem hr1 hr_lt hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_tight_slotted hr1 hr_lt
      (show tightPoolPhys r ≤ paFloor + remPhys by omega)
      (show tightPoolSlots6400 r ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred, show paFloor + remPhys - tightPoolPhys r =
      paFloor + (remPhys - tightPoolPhys r) by omega,
      show 6400 * saFloor + remSlots6400 - tightPoolSlots6400 r =
      6400 * saFloor + (remSlots6400 - tightPoolSlots6400 r) by omega] using h1
  · intro st st' newG pe se r physRem slotsRem hge _ hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_tight_mmap hge
      (show tightPoolPhys r ≤ paFloor + remPhys by omega)
      (show tightPoolSlots6400 r ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred, show paFloor + remPhys - tightPoolPhys r =
      paFloor + (remPhys - tightPoolPhys r) by omega,
      show 6400 * saFloor + remSlots6400 - tightPoolSlots6400 r =
      6400 * saFloor + (remSlots6400 - tightPoolSlots6400 r) by omega] using h1

@[expose] def rdlAllocTightSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      tightPoolPhys req ≤ remPhys ∧ tightPoolSlots6400 req ≤ remSlots6400⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - tightPoolPhys req) (remSlots6400 - tightPoolSlots6400 req)

@[simp] theorem rdlAllocTightSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    (rdlAllocTightSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocTightSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    (rdlAllocTightSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rust_alloc_deserHeap0_tight_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocTightSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    env.hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) env.hplR.ven_rust_alloc ?_
  rw [env.hplR.sym_rdl_alloc]
  have hven := env.hplR.ven_rdl_alloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocTightSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
        tightPoolPhys req ≤ remPhys ∧ tightPoolSlots6400 req ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm) (Reaches.pure_left fun ⟨hreq, h1, h1g, hal16, halReq, hpa, hsa⟩ => ?_)
  subst hreq
  sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hmax_gib2 : rb.x0.toNat ≤ maxMallocReqAt .gib2 := by
        rw [maxMallocReqAt_gib2]; exact h1g
      have hmalloc := malloc_deserHeap0_tight_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
        env.randPtr env.rand16 env.secureByte γ env.hm
        gid0 ma0 m0 paFloor saFloor rb.x0.toNat remPhys remSlots6400 hpa hsa
      sym_call hmalloc

@[expose] def reallocTightSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      tightPoolPhys newReq ≤ remPhys ∧ tightPoolSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + newReq ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    MallocngBlock γ rb'.x0 newReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - tightPoolPhys newReq) (remSlots6400 - tightPoolSlots6400 newReq)

@[simp] theorem reallocTightSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (reallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem reallocTightSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (reallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem realloc_deserHeap0_tight_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hp_rem : tightPoolPhys newReq ≤ remPhys) (hs_rem : tightPoolSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  let totP := paFloor + remPhys
  let totS := 6400 * saFloor + remSlots6400
  let totP' := paFloor + (remPhys - tightPoolPhys newReq)
  let totS' := 6400 * saFloor + (remSlots6400 - tightPoolSlots6400 newReq)
  let pa0 := reallocPhysCost newReq
  let sa0 := reallocSlotsCost newReq
  let P := DeserReallocPre gid0 ma0 m0 totP totS pa0 sa0
  let Q := DeserReallocPost gid0 ma0 m0 totP' totS'
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps env.muslDeps
  obtain ⟨hc1, hc2, _, hc_lf, hc_nf, hsc, hdeb, hd, hnl0⟩ :=
    deserPool_ctx_atoms env.muslDeps env.auxvPtr env.pairs env.randPtr env.rand16 env.secureByte
  have hm_call : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) newReq pa0 sa0 4880) := by
    refine libc_malloc_impl_req_pq_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (γ := γ)
      env.hplM deps env.hm newReq pa0 sa0 ?_ ?_ ?_ (hmeta_guard := fun _ _ _ _ _ _ => trivial)
    · intro st st'' pe se physRem slotsRem hr1 hlt _ _ hinv _ ⟨_, _, hP⟩ hstep
      have h1 := deserPoolPred_alloc_tight_slotted hr1 hlt
        (show tightPoolPhys newReq ≤ totP by omega)
        (show tightPoolSlots6400 newReq ≤ totS by omega) hinv hP hstep
      obtain ⟨_, hse_fl⟩ := deserPoolPred_pe_se_floor h1
      have hm_eq : pa0 - mallocPhysCost newReq = 0 ∧ sa0 - mallocSlotsCost newReq = 4 :=
        ⟨Nat.sub_self _, by unfold sa0 reallocSlotsCost; omega⟩
      unfold Q DeserReallocPost; rw [hm_eq.1, hm_eq.2]
      exact deserPoolPred_mono (by omega) (by omega) (by omega) (by omega) h1
    · intro st st' newG pe se physRem slotsRem hge _ _ _ hinv _ ⟨_, _, hP⟩ hstep
      have h1 := deserPoolPred_alloc_tight_mmap hge
        (show tightPoolPhys newReq ≤ totP by omega)
        (show tightPoolSlots6400 newReq ≤ totS by omega) hinv hP hstep
      obtain ⟨_, hse_fl⟩ := deserPoolPred_pe_se_floor h1
      have hm_eq : pa0 - mallocPhysCost newReq = 0 ∧ sa0 - mallocSlotsCost newReq = 4 :=
        ⟨Nat.sub_self _, by unfold sa0 reallocSlotsCost; omega⟩
      unfold Q DeserReallocPost; rw [hm_eq.1, hm_eq.2]
      exact deserPoolPred_mono (by omega) (by omega) (by omega) (by omega) h1
    · intro hge _ hmc st pe se _ _ ⟨_, _, hP⟩
      have hslot := gib2IfacePred_slot_bound (show Gib2IfacePred st pa0 pe sa0 se by
        have := hP.2; unfold Gib2IfacePred at *; omega)
      rw [maxMmapSlotReqAt_gib2]
      have hsb : VaGranularity.slotBytes .gib2 = 2 ^ 31 := rfl
      unfold mallocPhysCost at hmc
      simp only [Nat.not_lt.mpr hge, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize] at hmc
      omega
  have hf_call : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib2 Q γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) ptr oldReq (pa0 - mallocPhysCost newReq) (sa0 - mallocSlotsCost newReq) 1680) := by
    refine libc_free_block_pq_sym_ok_at (vg := .gib2) (P := Q) (Q := Q) (γ := γ)
      env.hplM deps (Entails.trans env.hm hc_lf) (Entails.trans env.hm hc_nf) (Entails.trans env.hm hsc)
      (Entails.trans env.hm hnl0) (Entails.trans env.hm hd) ptr oldReq
      (pa0 - mallocPhysCost newReq) (sa0 - mallocSlotsCost newReq) ?_
    intro st st2 _ _ pe se _ _ _ hgPos hidx hinv _ hQ hsl _ hpost
    have h1 := deserPoolPred_free_floor gid0 ma0 m0 totP' totS' hgPos hidx hinv hQ hsl hpost
    unfold Q DeserReallocPost
    exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) h1
  have hmremap : ReallocMremapReqStepAt .gib2 P Q ptr oldReq newReq pa0 sa0 := by
    have htot_eq : totP - tightPoolPhys newReq = totP' ∧ totS - tightPoolSlots6400 newReq = totS' :=
      ⟨by omega, by omega⟩
    dsimp only [P, Q]; rw [← htot_eq.1, ← htot_eq.2]
    exact deserPoolPred_mremap_tight_req gid0 ma0 m0 totP totS ptr oldReq newReq
      (by omega) (by omega)
  have hcore := realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (R := Q) (γ := γ)
    env.hplM deps (deserReallocPost_shiftMono gid0 ma0 m0 totP' totS')
    (Entails.trans env.hm hc1) (Entails.trans env.hm hc2) (Entails.trans env.hm hsc)
    (Entails.trans env.hm hdeb) (Entails.trans env.hm hd) ptr bs oldReq newReq pa0 sa0
    hm_call hf_call
    (deserPoolPred_inplace_req gid0 ma0 m0 totP totP' totS totS' ptr oldReq newReq
      (by omega) (by omega))
    hmremap
  refine abiCallOk_conseq_with_pre (φ := fun rb => rb.x1.toNat = newReq)
    hcore (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun h => pure_intro h.2.1))
    (fun rb _ => ?_) (fun rb rb' hx1 => ?_)
  · dsimp only [reallocTightSpec, reallocGrowReqStepSpecAt]
    refine pure_sepConj_elim_left fun ⟨e0, e1, ep, eb, eo, en1, en1g, _, _⟩ => ?_
    have hmax_r : newReq ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
    have hsl_b : mmapAllocPageBytes newReq 4080 ≤ VaGranularity.slotBytes .gib2 :=
      mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt (vg := .gib2)
        (by rw [maxMallocReqAt_gib2]; exact en1g)
    refine pure_sepConj_intro_left
      ⟨e0, e1, ep, eb, eo, en1, hmax_r, hsl_b, Nat.le_refl _, Nat.le_refl _⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine mallocngHeapP_rebudget fun st pe1 se1 _ hP0 => ?_
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP0
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_tight en1
    have hpa0_le : pa0 ≤ pe1 := by unfold pa0 reallocPhysCost; omega
    have hsa0_le : sa0 ≤ se1 := by unfold sa0 reallocSlotsCost; omega
    refine ⟨pe1 - pa0, se1 - sa0, by omega, by omega, rfl, rfl, ?_⟩
    rw [show pa0 + (pe1 - pa0) = pe1 by omega, show sa0 + (se1 - sa0) = se1 by omega]
    exact hP0
  · dsimp only [reallocTightSpec, reallocGrowReqStepSpecAt, reallocGrowSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
    rw [hx1] at h3 h4
    refine pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ ?_
    rw [hx1]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine mallocngHeapP_rebudget fun st pe2 se2 _ hQ => ?_
    exact ⟨(pa0 - reallocPhysCost newReq + freePhysRefund oldReq) + pe2,
      (sa0 - reallocSlotsCost newReq) + se2, by omega, by omega,
      by simpa [Q, DeserReallocPost, DeserPoolBPred] using hQ⟩

@[expose] def rdlReallocTightSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
      rb.x3.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      tightPoolPhys newReq ≤ remPhys ∧ tightPoolSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := (reallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
    remPhys remSlots6400).post

@[simp] theorem rdlReallocTightSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (rdlReallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlReallocTightSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (rdlReallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rust_realloc_deserHeap0_tight_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) tightPoolPhys tightPoolSlots6400 (fun _ => 0)
        ptr bs oldReq remPhys remSlots6400 4960) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlReallocSym)
    env.hplR.sym_rust_realloc hshim (by decide) (by decide) (by decide) env.hplR.ven_rust_realloc ?_
  rw [env.hplR.sym_rdl_realloc]
  have hven := env.hplR.ven_rdl_realloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [unifiedRdlReallocSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
        bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧
        1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 30 ∧
        tightPoolPhys rb.x3.toNat ≤ remPhys ∧ tightPoolSlots6400 rb.x3.toNat ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4960 ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hp_ne, hal16, halNew, hbs_le, hold_le, hn1, hn1g, hpa, hsa⟩ => ?_)
  have hr_call := realloc_deserHeap0_tight_sym_ok env ptr bs
    gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat remPhys remSlots6400 hpa hsa
  rw [Nat.add_zero]
  sym_stack_alloc 64; sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free; sym_call hr_call

theorem rust_realloc_deserHeap0_tight_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocTightSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  intro rb cap hsp hcap
  dsimp only [rdlReallocTightSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x3.toNat = newReq⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
          rb.x3.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
          tightPoolPhys newReq ≤ remPhys ∧ tightPoolSlots6400 newReq ≤ remSlots6400⌝ ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)))
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
          rb.x3.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
          tightPoolPhys newReq ≤ remPhys ∧ tightPoolSlots6400 newReq ≤ remSlots6400⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h.2.2.2.2.1 (by
          refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) (by sep_perm))) ?_
  refine Reaches.pure_left fun hx3 => ?_
  subst hx3
  have h := rust_realloc_deserHeap0_tight_unified_ok env ptr bs
    gid0 ma0 m0 paFloor saFloor oldReq remPhys remSlots6400 rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => by
    dsimp only [unifiedRdlReallocSpec, reallocTightSpec]
    rw [Nat.add_zero]; exact Entails.rfl) h
  dsimp only [unifiedRdlReallocSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun ⟨hx0, _, hal16, halNew, _, hp_ne, hbs_le, hold_le, hn1, hn1g, hpa, hsa⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hp_ne, hal16, halNew, hbs_le, hold_le, hn1, hn1g, hpa, hsa⟩ Entails.rfl

/-! ## 3. Canonical Tight `DeserHeap0` `AllocIface` Instance -/

/-- `DeserHeap0` is monotone (contravariant) in its remaining pool budgets `(remPhys, remSlots6400)`. -/
theorem deserHeap0_mono {γ : GName} {pl : LinkPlacement}
    {gid0 ma0 m0 paFloor saFloor rp1 rp2 rs1 rs2 : Nat}
    (hp : rp2 ≤ rp1) (hs : rs2 ≤ rs1) :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1 ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2 := by
  refine mallocngHeapP_rebudget fun _ pe se _ hP => ⟨pe, se, rfl, rfl, ?_⟩
  unfold DeserPoolBPred at hP ⊢
  exact deserPoolPred_mono (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _) hP

theorem rust_alloc_deserHeap0_tight_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) tightPoolPhys tightPoolSlots6400 remPhys remSlots6400 4880) := by
  intro rb cap hsp hcap
  have h := rust_alloc_deserHeap0_tight_sym_ok env gid0 ma0 m0 paFloor saFloor
    rb.x0.toNat remPhys remSlots6400 rb cap hsp hcap
  refine Reaches.mono_pre ?_ h
  dsimp only [unifiedRdlAllocSpec, rdlAllocTightSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
  exact pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl

theorem rust_dealloc_deserHeap0_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) (ptr : BitVec 64) (req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (unifiedRdlDeallocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (fun _ => 0) ptr req remPhys remSlots6400 1680) := by
  have hsym : extRustDeallocSym = rustDeallocSym := rfl
  have h := rust_dealloc_deserHeap0_ok env ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  rw [hsym] at h
  refine AbiCallOk.conseq
    (spec := freeBlockNoRefundSpec
      (fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (MallocngBlock γ) ptr req 0 0 1680)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) h
  dsimp only [freeBlockNoRefundSpec, unifiedRdlDeallocSpec]
  rw [Nat.add_zero]; exact Entails.rfl

/-- Canonical parametric `AllocIface` instance for `.gib2` `DeserHeap0` charging tight amortized
costs `(tightPoolPhys, tightPoolSlots6400)` with `maxReq = 2 ^ 30` and `0` free refund. -/
@[expose] def deserHeap0TightAllocIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) :
    AllocIface onExit pl ctx where
  Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
  Block := MallocngBlock γ
  maxReq := 2 ^ 30
  maxReq_le := by unfold MAX_MALLOC_REQ; omega
  allocPhys := tightPoolPhys
  allocSlots := tightPoolSlots6400
  reallocPhys := tightPoolPhys
  reallocSlots := tightPoolSlots6400
  freeRefund := fun _ => 0
  allocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  Heap_mono hp hs := deserHeap0_mono hp hs
  alloc_ok pa sa := rust_alloc_deserHeap0_tight_unified_ok env gid0 ma0 m0 paFloor saFloor pa sa
  realloc_ok ptr bs oldReq pa sa :=
    rust_realloc_deserHeap0_tight_unified_ok env ptr bs gid0 ma0 m0 paFloor saFloor oldReq pa sa
  dealloc_ok ptr req pa sa :=
    rust_dealloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor ptr req pa sa

end LibsignalBinary.Proofs.Spqr.PoolAlloc3a
