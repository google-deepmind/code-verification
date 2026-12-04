/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import GeneratedLean.RuntimeAtoms

/-!
# Pooled `malloc` / `rust_alloc` & `realloc` / `rust_realloc` Contracts (`Protocol.PoolAlloc5c1a`)

Part of [LibsignalBinary](../../../README.md).

Proves `.gib2` pooled `malloc`, `rust_alloc`, `realloc`, and `rust_realloc` contracts on
`DeserHeap0` spending `(poolAllocPhys req, poolAllocSlots6400 req)` for `1 ≤ req ≤ 2 ^ 30`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails GName AbiSpec AbiCallOk Reaches
  StackBelow VaGranularity ptsTo ptsToUninit regsOwn pure_elim pure_intro sepConj_elim_left
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngDepsIfaceAt MallocngBlock MallocngHeapPAt
  Gib2IfacePred maxMallocReqAt maxMallocReqAt_gib2 maxMmapSlotReqAt_gib2
  mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt
  mkMallocngIfaceGib2 reallocGrowSpec
  mallocOpenPoolStepSpecAt mallocReqStepSpec freeBlockStepSpec reallocGrowReqStepSpecAt
  malloc_open_pool_step_sym_ok_at libc_malloc_impl_req_pq_sym_ok_at
  libc_free_block_pq_sym_ok_at realloc_grow_req_pqr_sym_ok_at)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD
  mallocPhysCost mallocSlotsCost freePhysRefund reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSym rustReallocSym rdlReallocSym
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (mallocngHeapP_rebudget gib2IfacePred_slot_bound)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq_with_pre)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400 DeserPoolBPred
  DeserReallocPre DeserReallocPost deserReallocPost_shiftMono
  deserPoolPred_pe_se_floor deserPoolPred_mono
  deserPoolPred_alloc_slotted deserPoolPred_alloc_mmap deserPoolPred_free_floor
  deserPoolPred_inplace_req deserPoolPred_mremap_req)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPool_ctx_atoms)

theorem mallocCost_le_floor_add_pool {r : Nat} (hr1 : 1 ≤ r) :
    mallocPhysCost r ≤ 9500000 + poolAllocPhys r ∧ mallocSlotsCost r ≤ 32 := by
  by_cases hlt : r < MMAP_THRESHOLD
  · have hmp : mallocPhysCost r ≤ 1081344 := by
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
    have hms : mallocSlotsCost r = 32 := by unfold mallocSlotsCost; simp [hlt]
    exact ⟨by omega, by omega⟩
  · have hge : MMAP_THRESHOLD ≤ r := Nat.le_of_not_lt hlt
    have hmp : mallocPhysCost r ≤ r + 20500 := by
      unfold mallocPhysCost
      simp only [hlt, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega
    have hms : mallocSlotsCost r = 12 := by unfold mallocSlotsCost; simp [hlt]
    have hpp : 2 * r + 24576 = poolAllocPhys r := by
      unfold MMAP_THRESHOLD at hge; unfold poolAllocPhys
      simp [show r ≠ 0 by omega, show ¬ r ≤ 126 by omega]
    exact ⟨by omega, by omega⟩

theorem malloc_deserHeap0_req_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hp_rem : poolAllocPhys req ≤ remPhys) (hs_rem : poolAllocSlots6400 req ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = req)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req))
        (MallocngBlock γ) 4880) := by
  let P0 := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400)
  let Q0 := DeserPoolBPred gid0 ma0 m0 0 0
    (paFloor + (remPhys - poolAllocPhys req)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 req))
  refine malloc_open_pool_step_sym_ok_at (vg := .gib2) (P := P0) (Q := Q0)
    (reqCond := (· = req)) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm ?_ ?_ ?_
    (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
  · intro st pe se r hr1 _ hreq_eq _ hP
    subst hreq_eq
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool hr1
    exact ⟨by omega, by omega⟩
  · intro st st'' pe se r physRem slotsRem hr1 hr_lt hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_slotted hr1 hr_lt
      (show poolAllocPhys r ≤ paFloor + remPhys by omega)
      (show poolAllocSlots6400 r ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred, show paFloor + remPhys - poolAllocPhys r =
      paFloor + (remPhys - poolAllocPhys r) by omega,
      show 6400 * saFloor + remSlots6400 - poolAllocSlots6400 r =
      6400 * saFloor + (remSlots6400 - poolAllocSlots6400 r) by omega] using h1
  · intro st st' newG pe se r physRem slotsRem hge _ hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_mmap hge
      (show poolAllocPhys r ≤ paFloor + remPhys by omega)
      (show poolAllocSlots6400 r ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred, show paFloor + remPhys - poolAllocPhys r =
      paFloor + (remPhys - poolAllocPhys r) by omega,
      show 6400 * saFloor + remSlots6400 - poolAllocSlots6400 r =
      6400 * saFloor + (remSlots6400 - poolAllocSlots6400 r) by omega] using h1

@[expose] def rdlAllocDeserReqSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)

@[simp] theorem rdlAllocDeserReqSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocDeserReqSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdl_alloc_deserHeap0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocDeserReqSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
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
      have hmalloc := malloc_deserHeap0_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hm gid0 ma0 m0 paFloor saFloor rb.x0.toNat remPhys remSlots6400 hpa hsa
      sym_call hmalloc

theorem rust_alloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  exact rdl_alloc_deserHeap0_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hrdl hplR.ven_rdl_alloc hm gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400

@[expose] def reallocDeserReqSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + newReq ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    MallocngBlock γ rb'.x0 newReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem reallocDeserReqSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (reallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem reallocDeserReqSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (reallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem realloc_deserHeap0_req_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hp_rem : poolAllocPhys newReq ≤ remPhys) (hs_rem : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  let totP := paFloor + remPhys
  let totS := 6400 * saFloor + remSlots6400
  let totP' := paFloor + (remPhys - poolAllocPhys newReq)
  let totS' := 6400 * saFloor + (remSlots6400 - poolAllocSlots6400 newReq)
  let pa0 := reallocPhysCost newReq
  let sa0 := reallocSlotsCost newReq
  let P := DeserReallocPre gid0 ma0 m0 totP totS pa0 sa0
  let Q := DeserReallocPost gid0 ma0 m0 totP' totS'
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  obtain ⟨hc1, hc2, _, hc_lf, hc_nf, hsc, hdeb, hd, hnl0⟩ :=
    deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
  have hm_call : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) newReq pa0 sa0 4880) := by
    refine libc_malloc_impl_req_pq_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (γ := γ)
      hplM deps hm newReq pa0 sa0 ?_ ?_ ?_ (hmeta_guard := fun _ _ _ _ _ _ => trivial)
    · intro st st'' pe se physRem slotsRem hr1 hlt _ _ hinv _ ⟨_, _, hP⟩ hstep
      have h1 := deserPoolPred_alloc_slotted hr1 hlt
        (show poolAllocPhys newReq ≤ totP by omega)
        (show poolAllocSlots6400 newReq ≤ totS by omega) hinv hP hstep
      obtain ⟨_, hse_fl⟩ := deserPoolPred_pe_se_floor h1
      have hm_eq : pa0 - mallocPhysCost newReq = 0 ∧ sa0 - mallocSlotsCost newReq = 4 :=
        ⟨Nat.sub_self _, by unfold sa0 reallocSlotsCost; omega⟩
      unfold Q DeserReallocPost; rw [hm_eq.1, hm_eq.2]
      exact deserPoolPred_mono (by omega) (by omega) (by omega) (by omega) h1
    · intro st st' newG pe se physRem slotsRem hge _ _ _ hinv _ ⟨_, _, hP⟩ hstep
      have h1 := deserPoolPred_alloc_mmap hge
        (show poolAllocPhys newReq ≤ totP by omega)
        (show poolAllocSlots6400 newReq ≤ totS by omega) hinv hP hstep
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
      hplM deps (Entails.trans hm hc_lf) (Entails.trans hm hc_nf) (Entails.trans hm hsc)
      (Entails.trans hm hnl0) (Entails.trans hm hd) ptr oldReq
      (pa0 - mallocPhysCost newReq) (sa0 - mallocSlotsCost newReq) ?_
    intro st st2 _ _ pe se _ _ _ hgPos hidx hinv _ hQ hsl _ hpost
    have h1 := deserPoolPred_free_floor gid0 ma0 m0 totP' totS' hgPos hidx hinv hQ hsl hpost
    unfold Q DeserReallocPost
    exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) h1
  have hmremap : VerifiedLibraries.Mallocng.ReallocMremapReqStepAt .gib2 P Q ptr oldReq newReq pa0 sa0 := by
    have htot_eq : totP - poolAllocPhys newReq = totP' ∧ totS - poolAllocSlots6400 newReq = totS' :=
      ⟨by omega, by omega⟩
    dsimp only [P, Q]; rw [← htot_eq.1, ← htot_eq.2]
    exact deserPoolPred_mremap_req gid0 ma0 m0 totP totS ptr oldReq newReq
      (by omega) (by omega)
  have hcore := realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (R := Q) (γ := γ)
    hplM deps (deserReallocPost_shiftMono gid0 ma0 m0 totP' totS')
    (Entails.trans hm hc1) (Entails.trans hm hc2) (Entails.trans hm hsc)
    (Entails.trans hm hdeb) (Entails.trans hm hd) ptr bs oldReq newReq pa0 sa0
    hm_call hf_call
    (deserPoolPred_inplace_req gid0 ma0 m0 totP totP' totS totS' ptr oldReq newReq
      (by omega) (by omega))
    hmremap
  refine abiCallOk_conseq_with_pre (φ := fun rb => rb.x1.toNat = newReq)
    hcore (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun h => pure_intro h.2.1))
    (fun rb _ => ?_) (fun rb rb' hx1 => ?_)
  · dsimp only [reallocDeserReqSpec, reallocGrowReqStepSpecAt]
    refine pure_sepConj_elim_left fun ⟨e0, e1, ep, eb, eo, en1, en1g, _, _⟩ => ?_
    have hmax_r : newReq ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
    have hsl_b : VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes newReq 4080 ≤
        VaGranularity.slotBytes .gib2 :=
      mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt (vg := .gib2)
        (by rw [maxMallocReqAt_gib2]; exact en1g)
    refine pure_sepConj_intro_left
      ⟨e0, e1, ep, eb, eo, en1, hmax_r, hsl_b, Nat.le_refl _, Nat.le_refl _⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine mallocngHeapP_rebudget fun st pe1 se1 _ hP0 => ?_
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP0
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool en1
    have hpa0_le : pa0 ≤ pe1 := by unfold pa0 reallocPhysCost; omega
    have hsa0_le : sa0 ≤ se1 := by unfold sa0 reallocSlotsCost; omega
    refine ⟨pe1 - pa0, se1 - sa0, by omega, by omega, rfl, rfl, ?_⟩
    rw [show pa0 + (pe1 - pa0) = pe1 by omega, show sa0 + (se1 - sa0) = se1 by omega]
    exact hP0
  · dsimp only [reallocDeserReqSpec, reallocGrowReqStepSpecAt, reallocGrowSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
    rw [hx1] at h3 h4
    refine pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ ?_
    rw [hx1]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine mallocngHeapP_rebudget fun st pe2 se2 _ hQ => ?_
    exact ⟨(pa0 - reallocPhysCost newReq + freePhysRefund oldReq) + pe2,
      (sa0 - reallocSlotsCost newReq) + se2, by omega, by omega,
      by simpa [Q, DeserReallocPost, DeserPoolBPred] using hQ⟩

@[expose] def rdlReallocDeserReqSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
      rb.x3.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := (reallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
    remPhys remSlots6400).post

@[simp] theorem rdlReallocDeserReqSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlReallocDeserReqSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    (rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
      remPhys remSlots6400).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdl_realloc_deserHeap0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx
      (rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlReallocDeserReqSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
        rb.x3.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
        1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
        poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4960 ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hal16, halNew, hx3, hp_ne, hbs_le, hold_le, hn1, hn1g, hpa, hsa⟩ => ?_)
  have hr_call := realloc_deserHeap0_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hm ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 hpa hsa
  sym_stack_alloc 64; sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free; sym_call hr_call

theorem rust_realloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlReallocSym)
    hplR.sym_rust_realloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_realloc ?_
  rw [hplR.sym_rdl_realloc]
  exact rdl_realloc_deserHeap0_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hrdl hplR.ven_rdl_realloc hm ptr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
    remPhys remSlots6400

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
