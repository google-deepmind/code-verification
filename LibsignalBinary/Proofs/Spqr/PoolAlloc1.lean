/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep

/-!
# Pooled `RawVec` Growth & Foundation Barrel (`Spqr.PoolAlloc1`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `Spqr.PoolAlloc1a`, builds `deserHeap0PoolAllocIface` (`AllocIface` on `.gib2`
`DeserHeap0` charging `(poolAllocPhys, poolAllocSlots6400)`), and instantiates the unified
`RawVecBase` / `RawVec` contracts for `spqrFinishGrowAtom`, `spqrDoReserveAtom`, all five `Spqr`
`RawVec<T>::grow_one` monomorphizations, and `extGrowOneVecU8Sym`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc1

export LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS SpqrPoolEnv
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  enter_deserHeap0_any
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  enter_spqrSharedPool exit_spqrSharedPool
  sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  rust_dealloc_deserHeap0_ok dropGlue_deserHeap0_of_iface
  prostDecodeVarintOkPoolSpec prostDecodeVarintOkPoolSpec_frameX16
  prostDecodeVarintOkPoolSpec_frameX30
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc1a (prost_decode_varint_ok_deserHeap0)

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails GName AbiSpec AbiCallOk Reaches
  ptsTo ptsToU64 ptsToUninit
  sepConj_mono_right sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustDeallocSym rdlReallocSym
  rawVecGrowCapGen
  rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  rust_alloc_shim_tail_jump26_sym_ok
)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlReallocSpec unifiedRdlDeallocSpec
)
open LibsignalBinary.Proofs.Runtime.Defs (growOneVecU8Sym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok
  reallocDeserReqSpec_frameX16 reallocDeserReqSpec_frameX30 realloc_deserHeap0_req_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a (
  growOneElemPoolFreshSpec growOneElemPoolGrowSpec
  grow_one_vec_u8_pool_fresh_sym_ok grow_one_vec_u8_pool_realloc_sym_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (extGrowOneVecU8Sym extRustDeallocSym)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrFinishGrowAtom spqrDoReserveAtom reaches_pure_4th
  finishGrowFreshUnifiedSpec finishGrowReallocUnifiedSpec
  doReserveFreshUnifiedSpec doReserveGrowUnifiedSpec
  spqr_finish_grow_fresh_unified_atom_ok spqr_finish_grow_realloc_unified_atom_ok
  spqr_do_reserve_fresh_unified_atom_ok spqr_do_reserve_grow_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.RawVec (
  SpqrRawVecPlacement SpqrRawVecCodeCtx rawVecGrowOneCap
  rawVecGrowOneFreshUnifiedSpec rawVecGrowOneGrowUnifiedSpec
  growOneGf16Sym growOnePtSym growOnePtSliceSym growOnePolySym growOneChainEpochSym
  grow_one_gf16_fresh_unified_sym_ok grow_one_gf16_grow_unified_sym_ok
  grow_one_pt_fresh_unified_sym_ok grow_one_pt_grow_unified_sym_ok
  grow_one_ptslice_fresh_unified_sym_ok grow_one_ptslice_grow_unified_sym_ok
  grow_one_poly_fresh_unified_sym_ok grow_one_poly_grow_unified_sym_ok
  grow_one_chain_epoch_fresh_unified_sym_ok
)

/-! ## 1. Canonical `DeserHeap0` `AllocIface` (`poolAllocPhys` / `poolAllocSlots6400`) -/

theorem rust_alloc_deserHeap0_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) poolAllocPhys poolAllocSlots6400 remPhys remSlots6400 4880) := by
  intro rb cap hsp hcap
  have h := rust_alloc_deserHeap0_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
    env.randPtr env.rand16 env.secureByte γ env.hplR env.hrt env.hm
    gid0 ma0 m0 paFloor saFloor rb.x0.toNat remPhys remSlots6400 rb cap hsp hcap
  refine Reaches.mono_pre ?_ h
  dsimp only [unifiedRdlAllocSpec, rdlAllocDeserReqSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl

theorem rust_realloc_deserHeap0_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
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
  refine reaches_pure_4th
    fun ⟨hx0, hp_ne, hal16, halNew, hbs_le, hold_le, hn1, hn1g, hpa, hsa⟩ => ?_
  have hr_call := realloc_deserHeap0_req_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
    env.randPtr env.rand16 env.secureByte γ env.hm ptr bs
    gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat remPhys remSlots6400 hpa hsa
  rw [Nat.add_zero]
  sym_stack_alloc 64; sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free; sym_call hr_call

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

/-- Canonical parametric `AllocIface` instance for `.gib2` `DeserHeap0` charging
`(poolAllocPhys, poolAllocSlots6400)` with `maxReq = 2 ^ 30` and `0` free refund. -/
@[expose] def deserHeap0PoolAllocIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) :
    AllocIface onExit pl ctx where
  Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
  Block := MallocngBlock γ
  maxReq := 2 ^ 30
  maxReq_le := by unfold MAX_MALLOC_REQ; omega
  allocPhys := poolAllocPhys
  allocSlots := poolAllocSlots6400
  reallocPhys := poolAllocPhys
  reallocSlots := poolAllocSlots6400
  freeRefund := fun _ => 0
  allocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  Heap_mono hp hs := deserHeap0_mono γ pl hp hs
  alloc_ok pa sa := rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor pa sa
  realloc_ok ptr bs oldReq pa sa :=
    rust_realloc_deserHeap0_unified_ok env ptr bs gid0 ma0 m0 paFloor saFloor oldReq pa sa
  dealloc_ok ptr req pa sa :=
    rust_dealloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor ptr req pa sa

/-! ## 2. Pooled `spqrFinishGrowAtom` & `spqrDoReserveAtom` -/

@[expose] def spqrFinishGrowPoolFreshSpec (γ : GName) (pl : LinkPlacement) (outPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4880
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      rb.x5.toNat * rb.x3.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ newReq ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToUninit outPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrFinishGrowPoolFreshSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) :
    (spqrFinishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrFinishGrowPoolFreshSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) :
    (spqrFinishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def spqrFinishGrowPoolReallocSpec (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4960
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧ rb.x5.toNat * rb.x1.toNat = oldReq ∧
      rb.x5.toNat * rb.x3.toNat = newReq ∧
      bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ newReq ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrFinishGrowPoolReallocSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (spqrFinishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrFinishGrowPoolReallocSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (spqrFinishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqr_finish_grow_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (spqrFinishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
        remPhys remSlots6400) := by
  intro rb cap hsp hcap
  dsimp only [spqrFinishGrowPoolFreshSpec]
  refine reaches_pure_4th fun ⟨h1, h2, h3, hmul, h4, h5, h6, h7, h8, h9⟩ => ?_
  subst hmul
  have hu := spqr_finish_grow_fresh_unified_atom_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    outPtr remPhys remSlots6400 4880
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_fg_shim hpl.ven_fg_alloc (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) hu
  · dsimp only [finishGrowFreshUnifiedSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ Entails.rfl)))
  · dsimp only [finishGrowFreshUnifiedSpec]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    apply Entails.trans _ (sepExists_intro _ rb'.x0); sep_perm

theorem spqr_finish_grow_pool_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (spqrFinishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor
        oldReq newReq remPhys remSlots6400) := by
  intro rb cap hsp hcap
  dsimp only [spqrFinishGrowPoolReallocSpec]
  refine reaches_pure_4th
    fun ⟨h1, h2, h3, h4, h5, hold_mul, hnew_mul, h6, h7, h8, h9, h10, h11, h12, h13⟩ => ?_
  subst hold_mul hnew_mul
  have hu := spqr_finish_grow_realloc_unified_atom_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
    outPtr oldPtr bs remPhys remSlots6400 4960
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_fg_realloc
    (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400)
    rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) hu
  · dsimp only [finishGrowReallocUnifiedSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ Entails.rfl)))
  · dsimp only [finishGrowReallocUnifiedSpec]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    rw [Nat.add_zero]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    apply Entails.trans _ (sepExists_intro _ rb'.x0); sep_perm

@[expose] def spqrDoReservePoolFreshSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun rb _ =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrDoReservePoolFreshSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (ea es gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrDoReservePoolFreshSpec γ pl selfPtr oldPtr ea es gid0 ma0 m0 pf sf rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrDoReservePoolFreshSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (ea es gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrDoReservePoolFreshSpec γ pl selfPtr oldPtr ea es gid0 ma0 m0 pf sf rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def spqrDoReservePoolGrowSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemAlign elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun rb _ =>
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrDoReservePoolGrowSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (ea es oc gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrDoReservePoolGrowSpec γ pl selfPtr oldPtr bs ea es oc gid0 ma0 m0 pf sf rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrDoReservePoolGrowSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (ea es oc gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrDoReservePoolGrowSpec γ pl selfPtr oldPtr bs ea es oc gid0 ma0 m0 pf sf rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqr_do_reserve_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (spqrDoReservePoolFreshSpec γ pl selfPtr oldPtr elemAlign elemSize
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  spqr_do_reserve_fresh_unified_atom_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor)
    (MallocngBlock γ) (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr elemAlign elemSize remPhys remSlots6400 4880
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_do_res_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem spqr_do_reserve_pool_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemAlign elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (spqrDoReservePoolGrowSpec γ pl selfPtr oldPtr bs elemAlign elemSize oldCap
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  refine AbiCallOk.conseq
    (spec := doReserveGrowUnifiedSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (2 ^ 30) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
      selfPtr oldPtr elemAlign elemSize oldCap bs remPhys remSlots6400 4960)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (spqr_do_reserve_grow_unified_atom_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
      selfPtr oldPtr elemAlign elemSize oldCap bs remPhys remSlots6400 4960
      (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
      (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
      hpl.ven_do_res_fg hpl.ven_fg_realloc
      (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400))
  dsimp only [doReserveGrowUnifiedSpec, spqrDoReservePoolGrowSpec]
  rw [Nat.add_zero]; exact Entails.rfl

/-! ## 3. Pooled `RawVec<T>::grow_one` (`elemSize ∈ {2, 4, 16, 24, 112}` + `Vec<u8>`) -/

@[expose] def spqrGrowOnePoolFreshSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 2 ≤ elemSize ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrGrowOnePoolFreshSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (es gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr es gid0 ma0 m0 pf sf rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrGrowOnePoolFreshSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (es gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr es gid0 ma0 m0 pf sf rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def spqrGrowOnePoolGrowSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ 2 ≤ elemSize ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem spqrGrowOnePoolGrowSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (es oc gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs es oc gid0 ma0 m0 pf sf rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrGrowOnePoolGrowSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (es oc gid0 ma0 m0 pf sf rp rs : Nat) :
    (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs es oc gid0 ma0 m0 pf sf rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem spqrGrowOnePoolFresh_of_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pc selfPtr oldPtr : BitVec 64}
    {elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    (h : AbiCallOk onExit pc ctx
      (rawVecGrowOneFreshUnifiedSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) poolAllocPhys poolAllocSlots6400 selfPtr oldPtr elemSize remPhys remSlots6400 4880)) :
    AbiCallOk onExit pc ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr elemSize gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  refine AbiCallOk.conseq
    (spec := rawVecGrowOneFreshUnifiedSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (2 ^ 30) poolAllocPhys poolAllocSlots6400 selfPtr oldPtr elemSize remPhys remSlots6400 4880)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h
  dsimp only [spqrGrowOnePoolFreshSpec, rawVecGrowOneFreshUnifiedSpec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, _, h4, h5, h6⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h4, h5, h6⟩ Entails.rfl

private theorem spqrGrowOnePoolGrow_of_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pc selfPtr oldPtr : BitVec 64}
    {bs : List (BitVec 8)} {elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    (h : AbiCallOk onExit pc ctx
      (rawVecGrowOneGrowUnifiedSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) poolAllocPhys poolAllocSlots6400 (fun _ => 0) selfPtr oldPtr elemSize oldCap bs
        remPhys remSlots6400 4960)) :
    AbiCallOk onExit pc ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs elemSize oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  refine AbiCallOk.conseq
    (spec := rawVecGrowOneGrowUnifiedSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
      (2 ^ 30) poolAllocPhys poolAllocSlots6400 (fun _ => 0) selfPtr oldPtr elemSize oldCap bs
      remPhys remSlots6400 4960)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [spqrGrowOnePoolGrowSpec, rawVecGrowOneGrowUnifiedSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩ Entails.rfl
  · dsimp only [rawVecGrowOneGrowUnifiedSpec, spqrGrowOnePoolGrowSpec]
    rw [Nat.add_zero]; exact Entails.rfl

theorem grow_one_gf16_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 2 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolFresh_of_unified <| grow_one_gf16_fresh_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr remPhys remSlots6400 4880 hpl.sym_grow_gf16
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_gf16_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem grow_one_gf16_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs 2 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolGrow_of_unified <| grow_one_gf16_grow_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
    selfPtr oldPtr oldCap bs remPhys remSlots6400 4960 hpl.sym_grow_gf16
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_gf16_fg hpl.ven_fg_realloc
    (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400)

theorem grow_one_pt_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 4 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolFresh_of_unified <| grow_one_pt_fresh_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr remPhys remSlots6400 4880 hpl.sym_grow_pt
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_pt_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem grow_one_pt_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs 4 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolGrow_of_unified <| grow_one_pt_grow_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
    selfPtr oldPtr oldCap bs remPhys remSlots6400 4960 hpl.sym_grow_pt
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_pt_fg hpl.ven_fg_realloc
    (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400)

theorem grow_one_ptslice_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 16 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolFresh_of_unified <| grow_one_ptslice_fresh_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr remPhys remSlots6400 4880 hpl.sym_grow_ptslice
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_ptslice_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem grow_one_ptslice_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs 16 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolGrow_of_unified <| grow_one_ptslice_grow_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
    selfPtr oldPtr oldCap bs remPhys remSlots6400 4960 hpl.sym_grow_ptslice
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_ptslice_fg hpl.ven_fg_realloc
    (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400)

theorem grow_one_poly_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 24 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolFresh_of_unified <| grow_one_poly_fresh_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr remPhys remSlots6400 4880 hpl.sym_grow_poly
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_poly_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem grow_one_poly_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs 24 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolGrow_of_unified <| grow_one_poly_grow_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400 (fun _ => 0)
    selfPtr oldPtr oldCap bs remPhys remSlots6400 4960 hpl.sym_grow_poly
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_poly_fg hpl.ven_fg_realloc
    (fun oR => rust_realloc_deserHeap0_unified_ok env oldPtr bs gid0 ma0 m0 paFloor saFloor oR remPhys remSlots6400)

theorem grow_one_chain_epoch_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : SpqrRawVecPlacement pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 112 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  spqrGrowOnePoolFresh_of_unified <| grow_one_chain_epoch_fresh_unified_sym_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
    (2 ^ 30) (by unfold MAX_MALLOC_REQ; omega) poolAllocPhys poolAllocSlots6400
    selfPtr oldPtr remPhys remSlots6400 4880 hpl.sym_grow_epoch
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hpl.ven_grow_epoch_fg hpl.ven_fg_shim hpl.ven_fg_alloc
    (rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt)
    (rust_alloc_deserHeap0_unified_ok env gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

theorem grow_one_vec_u8_spqr_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (spqrGrowOnePoolFreshSpec γ pl selfPtr oldPtr 24 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  have hsym : extGrowOneVecU8Sym = growOneVecU8Sym := rfl
  rw [hsym]
  refine AbiCallOk.conseq
    (spec := growOneElemPoolFreshSpec γ pl selfPtr oldPtr 24 gid0 ma0 m0 paFloor saFloor
      remPhys remSlots6400)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (grow_one_vec_u8_pool_fresh_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
      env.randPtr env.rand16 env.secureByte γ selfPtr oldPtr gid0 ma0 m0 paFloor saFloor
      remPhys remSlots6400 env.hplR env.hrt env.hm)
  dsimp only [spqrGrowOnePoolFreshSpec, growOneElemPoolFreshSpec]
  refine pure_sepConj_elim_left fun ⟨h1, h2, _, h4, h5, h6⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, by decide, h4, h5, h6⟩ Entails.rfl

theorem grow_one_vec_u8_spqr_pool_grow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (spqrGrowOnePoolGrowSpec γ pl selfPtr oldPtr bs 24 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  have hsym : extGrowOneVecU8Sym = growOneVecU8Sym := rfl
  rw [hsym]
  refine AbiCallOk.conseq
    (spec := growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 24 oldCap gid0 ma0 m0 paFloor saFloor
      remPhys remSlots6400)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (grow_one_vec_u8_pool_realloc_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
      env.randPtr env.rand16 env.secureByte γ selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor
      remPhys remSlots6400 env.hplR env.hrt env.hm)
  dsimp only [spqrGrowOnePoolGrowSpec, growOneElemPoolGrowSpec,
    LibsignalBinary.Proofs.Protocol.AllocGrow.rawVecGrowOneCap, rawVecGrowOneCap]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, by decide, h7, h8, h9⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.PoolAlloc1
